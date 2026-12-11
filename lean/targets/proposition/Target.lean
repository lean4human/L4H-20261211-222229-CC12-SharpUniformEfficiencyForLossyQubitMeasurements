import Mathlib

open scoped BigOperators ComplexOrder Matrix

def wishpool_target_prop : Prop :=
  let QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
  let blochMatrix (r : Fin 3 → ℝ) : QubitMatrix :=
    !![(r 2 : ℂ), (r 0 : ℂ) - (r 1 : ℂ) * Complex.I;
       (r 0 : ℂ) + (r 1 : ℂ) * Complex.I, -(r 2 : ℂ)]
  let effect (η : ℝ) (r : Fin 3 → ℝ) (b : Fin 3) : QubitMatrix :=
    if b = 2 then ((1 - η : ℝ) : ℂ) • (1 : QubitMatrix)
    else (η : ℂ) • ((1 / 2 : ℂ) • ((1 : QubitMatrix) +
      blochMatrix (if b = 0 then r else -r)))
  let jointlyMeasurable (n : ℕ) (η : ℝ) (r : Fin (n + 3) → Fin 3 → ℝ) : Prop :=
    ∃ (E : Fin 2 → Fin 3 → Fin (n + 3) → QubitMatrix) (W : Fin 2 → QubitMatrix),
      (∀ g b y, Matrix.PosSemidef (E g b y)) ∧
      (∀ y, (∑ g : Fin 2, ∑ b : Fin 3, E g b y) = (1 : QubitMatrix)) ∧
      (∀ g y, (∑ b : Fin 3, E g b y) = W g) ∧
      (∀ b y, (∑ g : Fin 2, E g b y) = effect η (r y) b) ∧
      (∀ g, Matrix.PosSemidef (W g - E g 2 0)) ∧
      (∀ (g b : Fin 2), E g b.castSucc 0 = if b = g then W g - E g 2 0 else 0)
  ∀ (n : ℕ) (θ η : ℝ), 0 ≤ θ → θ ≤ Real.pi / 2 → 0 ≤ η → η ≤ 1 →
    ((∀ (r : Fin (n + 3) → Fin 3 → ℝ),
      (∀ y, (∑ i : Fin 3, (r y i) ^ 2) = 1) →
      (∀ y, y ≠ 0 → Real.cos θ ≤ abs (∑ i : Fin 3, r 0 i * r y i)) →
      (∃ y, y ≠ 0 ∧ abs (∑ i : Fin 3, r 0 i * r y i) = Real.cos θ) →
      jointlyMeasurable n η r) ↔
    η ≤ (1 + Real.sin θ) / (1 + 2 * Real.sin θ))
