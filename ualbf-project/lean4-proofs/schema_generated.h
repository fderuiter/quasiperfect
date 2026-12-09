// AUTO-GENERATED from schema_manifest.json. DO NOT EDIT.

#ifndef SCHEMA_GENERATED_H
#define SCHEMA_GENERATED_H

#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
#include <assert.h>

#ifndef _Static_assert
#  if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
     /* C11 native _Static_assert */
#  elif defined(__GNUC__) || defined(__clang__)
#    define _Static_assert(expr, msg) __extension__ _Static_assert(expr, msg)
#  else
#    define SCHEMA_STATIC_ASSERT_CONCAT_IMPL(a, b) a ## b
#    define SCHEMA_STATIC_ASSERT_CONCAT(a, b) SCHEMA_STATIC_ASSERT_CONCAT_IMPL(a, b)
#    define _Static_assert(expr, msg) typedef char SCHEMA_STATIC_ASSERT_CONCAT(static_assertion_failed_, __LINE__)[(expr) ? 1 : -1]
#  endif
#endif

#define EXPORTED_SCHEMA_MANIFEST_HASH "4356990b4ddf37c8639a9fa8143d1a2aa8938124779eb718075e7c873a8bfbc7"

typedef struct U512Data {
    uint64_t limbs[8];
} U512Data;

typedef struct PrefixTransport {
    U512Data n_l;
    U512Data s_l;
    size_t last_idx;
    const uint64_t* factors;
    size_t factors_len;
    const U512Data* sigma_factors;
    size_t sigma_factors_len;
    const uint64_t* sigma_factors_u64;
    size_t sigma_factors_u64_len;
    const uint64_t* active_mask;
    size_t active_mask_len;
    uint32_t sigma_mod24;
    uint8_t sigma_mod72;
    uint8_t sigma_mod5;
    uint8_t special_factor_parity;
} PrefixTransport;

typedef PrefixTransport SearchStateTransport;

_Static_assert(offsetof(PrefixTransport, n_l) == 0, "PrefixTransport.n_l offset mismatch");
_Static_assert(offsetof(PrefixTransport, s_l) == 64, "PrefixTransport.s_l offset mismatch");
_Static_assert(offsetof(PrefixTransport, last_idx) == 128, "PrefixTransport.last_idx offset mismatch");
_Static_assert(offsetof(PrefixTransport, factors) == 136, "PrefixTransport.factors offset mismatch");
_Static_assert(offsetof(PrefixTransport, factors_len) == 144, "PrefixTransport.factors_len offset mismatch");
_Static_assert(offsetof(PrefixTransport, sigma_factors) == 152, "PrefixTransport.sigma_factors offset mismatch");
_Static_assert(offsetof(PrefixTransport, sigma_factors_len) == 160, "PrefixTransport.sigma_factors_len offset mismatch");
_Static_assert(offsetof(PrefixTransport, sigma_factors_u64) == 168, "PrefixTransport.sigma_factors_u64 offset mismatch");
_Static_assert(offsetof(PrefixTransport, sigma_factors_u64_len) == 176, "PrefixTransport.sigma_factors_u64_len offset mismatch");
_Static_assert(offsetof(PrefixTransport, active_mask) == 184, "PrefixTransport.active_mask offset mismatch");
_Static_assert(offsetof(PrefixTransport, active_mask_len) == 192, "PrefixTransport.active_mask_len offset mismatch");
_Static_assert(offsetof(PrefixTransport, sigma_mod24) == 200, "PrefixTransport.sigma_mod24 offset mismatch");
_Static_assert(offsetof(PrefixTransport, sigma_mod72) == 204, "PrefixTransport.sigma_mod72 offset mismatch");
_Static_assert(offsetof(PrefixTransport, sigma_mod5) == 205, "PrefixTransport.sigma_mod5 offset mismatch");
_Static_assert(offsetof(PrefixTransport, special_factor_parity) == 206, "PrefixTransport.special_factor_parity offset mismatch");
_Static_assert(sizeof(PrefixTransport) == 208, "PrefixTransport size mismatch");

#endif // SCHEMA_GENERATED_H
