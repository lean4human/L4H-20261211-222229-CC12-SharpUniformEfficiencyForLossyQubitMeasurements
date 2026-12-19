import Bloch

namespace Loss
open Matrix Finset
open scoped ComplexOrder
noncomputable section

def F (x : V) (A : Q) := (B x * A).trace.re

lemma Fadd (x : V) (A C : Q) : F x (A+C) = F x A + F x C := by
  simp [F,mul_add,trace_add]
lemma Fzero (x : V) : F x 0 = 0 := by simp [F]
lemma Fneg (x : V) (A : Q) : F (-x) A = -F x A := by simp [F,negB]
lemma trB (x : V) : (B x).trace=0 := by simp [B,trace,Fin.sum_univ_two]
lemma Funit (x : V) (a : ℝ) : F x ((a:ℂ) • (1:Q)) = 0 := by
  simp [F,Matrix.mul_smul,trace_smul,trB]

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma trPos {A C : Q} (ha : A.PosSemidef) (hc : C.PosSemidef) : 0 ≤ (A*C).trace.re := by
  obtain ⟨X,hx⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr ha)
  change A = X*Xᴴ at hx
  rw [hx,Matrix.mul_assoc,trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hc.conjTranspose_mul_mul_same X).trace_nonneg).1

lemma upper {A : Q} (ha : A.PosSemidef) (x : V) (a : ℝ) (ha' : 0 ≤ a)
    (hx : dot x x ≤ a^2) : F x A ≤ a*A.trace.re := by
  have h := trPos (cone a (-x) ha' (by rw [dotNeg]; exact hx)) ha
  rw [negB,add_mul,Matrix.smul_mul,Matrix.one_mul,neg_mul,trace_add,trace_smul,
    trace_neg,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.neg_re] at h
  unfold F
  linarith

lemma unitBound {A : Q} (ha : A.PosSemidef) {x : V} (hx : dot x x=1) :
    F x A ≤ A.trace.re := by simpa using upper ha x 1 (by norm_num) (by rw [hx];norm_num)

lemma orthogonal {x v : V} (hx : dot x x=1) (hv : dot v v=1) (ho : dot x v=0)
    {A : Q} (ha : A.PosSemidef) (he : F x A = A.trace.re) : F v A = 0 := by
  have h (t : ℝ) : t*F v A ≤ t^2*A.trace.re := by
    have hd : dot ((1:ℝ) • x - (-t) • v) ((1:ℝ) • x - (-t) • v) ≤ (1+t^2)^2 := by
      simp only [dot,Fin.sum_univ_three,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at *
      have hsq := sq_nonneg (t^2)
      linear_combination hx + t^2*hv + 2*t*ho + hsq + sq_nonneg t
    have hl := upper ha _ _ (show 0 ≤ 1+t^2 by positivity) hd
    unfold F at *
    rw [subB,Complex.ofReal_one,one_smul,Complex.ofReal_neg,neg_smul,sub_neg_eq_add,
      add_mul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul,Complex.add_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] at hl
    linarith
  have ht : 0 ≤ A.trace.re := (Complex.nonneg_iff.mp ha.trace_nonneg).1
  have hu := h (F v A / (1+A.trace.re))
  field_simp at hu
  nlinarith

lemma projTrace {x : V} (hx : dot x x=1) (η : ℝ) :
    F x ((η:ℂ) • P x) = η ∧ ((η:ℂ) • P x).trace.re = η := by
  unfold F P
  simp only [Matrix.mul_smul,mul_add,Matrix.mul_one,sqB,hx,Complex.ofReal_one,one_smul,
    trace_smul,trace_add,trB,trace_one,smul_eq_mul]
  norm_num [Complex.mul_re]
  <;> ring

lemma transverse {x v : V} (hx : dot x x=1) (hv : dot v v=1) (ho : dot x v=0)
    {A C : Q} (ha : A.PosSemidef) (hc : C.PosSemidef)
    {η : ℝ} (hm : A+C=(η:ℂ) • P x) : F v A=0 := by
  obtain ⟨h1,h2⟩ := projTrace hx η
  rw [← hm,Fadd] at h1
  rw [← hm,trace_add,Complex.add_re] at h2
  exact orthogonal hx hv ho ha (by linarith [unitBound ha hx,unitBound hc hx])

lemma noise {A C : Q} (ha : A.PosSemidef) (hc : C.PosSemidef)
    {δ : ℝ} (hm : A+C=(δ:ℂ) • (1:Q)) {v : V} (hv : dot v v=1) : F v A ≤ δ := by
  have h := Funit v δ
  rw [← hm,Fadd] at h
  have hn := unitBound hc (show dot (-v) (-v)=1 by rw [dotNeg,hv])
  rw [Fneg] at hn
  have hs := congrArg (fun X => (Matrix.trace X).re) hm
  norm_num [trace_add,trace_smul,trace_one,Complex.mul_re] at hs
  linarith [unitBound ha hv]

end
end Loss
