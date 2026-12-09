use super::*;

#[test]
fn test_framing_length_prefix_roundtrip() {
    let msg = Message::RequestWork;
    let mut buf = Vec::new();
    write_framed_msg(&mut buf, &msg).unwrap();

    // Verify length prefix
    assert!(buf.len() > 4);
    let len_bytes: [u8; 4] = buf[..4].try_into().unwrap();
    let payload_len = u32::from_be_bytes(len_bytes) as usize;
    assert_eq!(payload_len, buf.len() - 4);

    // Read framed payload
    let mut cursor = std::io::Cursor::new(buf);
    let recv: Message = recv_message(&mut cursor).unwrap();
    match recv {
        Message::RequestWork => {}
        _ => panic!("Unexpected message type"),
    }
}

#[test]
fn test_coalesced_and_fragmented_frames() {
    let msg1 = Message::RequestWork;
    let msg2 = Message::Heartbeat;
    let msg3 = Message::WorkUnit(Some(WorkAssignment {
        work_unit_id: 7,
        attempt_id: 2,
        range: RangeWorkUnit {
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
            start_bound: vec![1, 2, 3],
            end_bound: vec![4, 5, 6],
        },
    }));

    let mut buf = Vec::new();
    write_framed_msg(&mut buf, &msg1).unwrap();
    write_framed_msg(&mut buf, &msg2).unwrap();
    write_framed_msg(&mut buf, &msg3).unwrap();

    let mut cursor = std::io::Cursor::new(buf);

    let r1: Message = recv_message(&mut cursor).unwrap();
    match r1 {
        Message::RequestWork => {}
        _ => panic!("Expected RequestWork"),
    }

    let r2: Message = recv_message(&mut cursor).unwrap();
    match r2 {
        Message::Heartbeat => {}
        _ => panic!("Expected Heartbeat"),
    }

    let r3: Message = recv_message(&mut cursor).unwrap();
    match r3 {
        Message::WorkUnit(Some(assignment)) => {
            assert_eq!(assignment.work_unit_id, 7);
            assert_eq!(assignment.attempt_id, 2);
            assert_eq!(assignment.range.start_bound, vec![1, 2, 3]);
            assert_eq!(assignment.range.end_bound, vec![4, 5, 6]);
        }
        _ => panic!("Expected WorkUnit"),
    }
}

#[test]
fn test_max_frame_bound_exceeded() {
    let mut buf = Vec::new();
    // Claim length = 17 MB (exceeds 16 MB limit)
    let huge_len: u32 = 17 * 1024 * 1024;
    buf.extend_from_slice(&huge_len.to_be_bytes());
    buf.extend_from_slice(&[0u8; 100]); // Dummy bytes

    let mut cursor = std::io::Cursor::new(buf);
    let res = read_framed_payload(&mut cursor);
    assert!(res.is_err());
    let err = res.unwrap_err();
    assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
    assert!(err.to_string().contains("exceeds max frame limit"));
}

#[test]
fn test_corrupt_payload_graceful_error() {
    let mut buf = Vec::new();
    let payload = b"invalid json content {";
    let len_bytes = (payload.len() as u32).to_be_bytes();
    buf.extend_from_slice(&len_bytes);
    buf.extend_from_slice(payload);

    let mut cursor = std::io::Cursor::new(buf);
    let res: std::io::Result<Message> = recv_message(&mut cursor);
    assert!(res.is_err());
    assert_eq!(res.unwrap_err().kind(), std::io::ErrorKind::InvalidData);
}

#[test]
fn test_tcp_controller_worker_end_to_end() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let local_addr = listener.local_addr().unwrap();

    let server_thread = thread::spawn(move || {
        let (stream, _) = listener.accept().unwrap();
        let mut reader = stream.try_clone().unwrap();
        let stream_mutex = Arc::new(Mutex::new(stream));

        // Receive RequestWork
        let msg: Message = recv_message(&mut reader).unwrap();
        match msg {
            Message::RequestWork => {}
            _ => panic!("Expected RequestWork"),
        }

        // Send WorkUnit
        let unit = WorkAssignment {
            work_unit_id: 0,
            attempt_id: 1,
            range: RangeWorkUnit {
                partition: crate::obstruction::Mod3Partition::DivisibleBy3,
                start_bound: vec![10],
                end_bound: vec![20],
            },
        };
        send_message(&stream_mutex, &Message::WorkUnit(Some(unit))).unwrap();

        // Receive Event
        let msg2: Message = recv_message(&mut reader).unwrap();
        match msg2 {
            Message::Event(_) | Message::Heartbeat => {}
            _ => panic!("Expected Event or Heartbeat"),
        }
    });

    let client_stream = TcpStream::connect(local_addr).unwrap();
    let mut client_reader = client_stream.try_clone().unwrap();
    let client_mutex = Arc::new(Mutex::new(client_stream));

    // Send RequestWork
    send_message(&client_mutex, &Message::RequestWork).unwrap();

    // Recv WorkUnit
    let resp: Message = recv_message(&mut client_reader).unwrap();
    match resp {
        Message::WorkUnit(Some(assignment)) => {
            assert_eq!(assignment.range.start_bound, vec![10]);
            assert_eq!(assignment.range.end_bound, vec![20]);
        }
        _ => panic!("Expected WorkUnit"),
    }

    // Send Event
    send_message(
        &client_mutex,
        &Message::Event(crate::events::SearchEvent::Phase {
            phase: 1,
            name: "Test".to_string(),
        }),
    )
    .unwrap();

    server_thread.join().unwrap();
}

#[test]
fn test_concurrent_mutex_writes() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let local_addr = listener.local_addr().unwrap();

    let num_threads = 10;
    let msgs_per_thread = 50;

    let server_thread = thread::spawn(move || {
        let (stream, _) = listener.accept().unwrap();
        let mut reader = stream.try_clone().unwrap();

        let total_expected = num_threads * msgs_per_thread;
        let mut received = 0;
        while received < total_expected {
            let msg: Message = recv_message(&mut reader).unwrap();
            match msg {
                Message::Heartbeat => received += 1,
                _ => panic!("Expected Heartbeat message"),
            }
        }
        assert_eq!(received, total_expected);
    });

    let client_stream = TcpStream::connect(local_addr).unwrap();
    let client_mutex = Arc::new(Mutex::new(client_stream));

    let mut handles = Vec::new();
    for _ in 0..num_threads {
        let mutex_clone = Arc::clone(&client_mutex);
        handles.push(thread::spawn(move || {
            for _ in 0..msgs_per_thread {
                send_message(&mutex_clone, &Message::Heartbeat).unwrap();
            }
        }));
    }

    for h in handles {
        h.join().unwrap();
    }

    server_thread.join().unwrap();
}
