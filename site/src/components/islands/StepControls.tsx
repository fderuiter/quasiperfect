import { useEffect } from 'preact/hooks';

export interface StepControlsProps {
  idPrefix: string;
  stepIndex: number;
  totalSteps: number;
  stepLabel: string;
  isPlaying: boolean;
  reducedMotion: boolean;
  onPrev: () => void;
  onNext: () => void;
  onTogglePlay: () => void;
  onReset: () => void;
  onToggleReducedMotion: () => void;
}

export function useReducedMotionPreference(setReducedMotion: (v: boolean) => void) {
  useEffect(() => {
    if (typeof window === 'undefined' || !window.matchMedia) return;
    const mq = window.matchMedia('(prefers-reduced-motion: reduce)');
    setReducedMotion(mq.matches);
    const handler = (e: MediaQueryListEvent) => setReducedMotion(e.matches);
    mq.addEventListener('change', handler);
    return () => mq.removeEventListener('change', handler);
  }, [setReducedMotion]);
}

export default function StepControls({
  idPrefix,
  stepIndex,
  totalSteps,
  stepLabel,
  isPlaying,
  reducedMotion,
  onPrev,
  onNext,
  onTogglePlay,
  onReset,
  onToggleReducedMotion,
}: StepControlsProps) {
  return (
    <div class="step-toolbar" role="toolbar" aria-label="Diagram step and motion controls">
      <div class="button-group">
        <button
          id={`${idPrefix}-play`}
          type="button"
          class="chip-btn"
          aria-pressed={isPlaying}
          onClick={onTogglePlay}
        >
          {isPlaying ? '⏸ Pause' : '▶ Play'}
        </button>
        <button
          id={`${idPrefix}-prev`}
          type="button"
          class="chip-btn"
          onClick={onPrev}
          aria-label="Previous step"
        >
          ← Prev
        </button>
        <button
          id={`${idPrefix}-next`}
          type="button"
          class="chip-btn"
          onClick={onNext}
          aria-label="Next step"
        >
          Next →
        </button>
        <button
          id={`${idPrefix}-reset`}
          type="button"
          class="chip-btn"
          onClick={onReset}
        >
          ↺ Reset
        </button>
      </div>

      <div class="step-status" aria-live="polite">
        <strong>
          Step {stepIndex + 1} of {totalSteps}:
        </strong>{' '}
        <span>{stepLabel}</span>
      </div>

      <button
        id={`${idPrefix}-motion`}
        type="button"
        class="chip-btn motion-toggle"
        aria-pressed={reducedMotion}
        onClick={onToggleReducedMotion}
      >
        {reducedMotion ? '◼ Reduced motion: ON' : '◻ Reduced motion: OFF'}
      </button>
    </div>
  );
}
