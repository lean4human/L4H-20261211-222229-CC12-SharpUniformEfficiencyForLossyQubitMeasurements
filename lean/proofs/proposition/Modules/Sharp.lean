import Transverse
import Parent

namespace Loss
open Matrix Finset
open scoped ComplexOrder
noncomputable section

lemma common {n : ℕ} (r : Fin (n+3) → V) (η : ℝ) (h : ∀ y, dot (r y) (r y)=1)
    (hj : JM η r) :
    ∃ A : Q, 2*η-1 ≤ F (r 0) A ∧
      ∀ y v, dot v v=1 → dot (r y) v=0 → F v A ≤ 1-η := by
  obtain ⟨E,W,hp,_,hw,hm,_,hg⟩ := hj
  simp only [Fin.sum_univ_two] at hm
  simp only [Fin.sum_univ_three] at hw
  have loss (y : Fin (n+3)) (v : V) (hv : dot v v=1) :
      F v (E 0 2 y) ≤ 1-η :=
    noise (hp 0 2 y) (hp 1 2 y) (by simpa [effect] using hm 2 y) hv
  refine ⟨W 0,?_,?_⟩
  · have h0 : E 1 0 0=0 := by simpa using hg 1 0
    have h1 : E 0 1 0=0 := by simpa using hg 0 1
    have hc : E 0 0 0 = (η:ℂ) • P (r 0) := by simpa [effect,h0] using hm 0 0
    have ht := loss 0 (-(r 0)) (by rw [dotNeg,h])
    rw [Fneg] at ht
    rw [← hw 0 0,h1,add_zero,hc,Fadd,(projTrace (h 0) η).1]
    linarith
  · intro y v hv ho
    have h0 : F v (E 0 0 y)=0 :=
      transverse (h y) hv ho (hp 0 0 y) (hp 1 0 y) (η:=η) (by simpa [effect] using hm 0 y)
    have h1 : F v (E 0 1 y)=0 :=
      transverse (show dot (-r y) (-r y)=1 by rw [dotNeg,h]) hv
        (by simp [dot] at ho ⊢; simpa using ho) (hp 0 1 y) (hp 1 1 y)
        (η:=η) (by simpa [effect] using hm 1 y)
    rw [← hw 0 y,Fadd,Fadd,h0,h1,zero_add,zero_add]
    exact loss y v hv

def axis (a b : ℝ) : V := ![a,0,b]
lemma axes (a b c d : ℝ) : dot (axis a b) (axis c d) = a*c+b*d := by
  simp [dot,axis,Fin.sum_univ_three]

lemma cancel (A : Q) (s c : ℝ) :
    F (axis (-c) s) A + F (axis c s) A = 2*s*F (axis 0 1) A := by
  have h : B (axis (-c) s) + B (axis c s) = ((2*s:ℝ):ℂ) • B (axis 0 1) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [B,axis] <;> ring
  unfold F
  rw [← Complex.add_re,← trace_add,← add_mul,h,Matrix.smul_mul,trace_smul,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

def family (n : ℕ) (s c : ℝ) (y : Fin (n+3)) : V :=
  if y.val=0 then axis 0 1 else if y.val=1 then axis s c else axis (-s) c

lemma sharp (n : ℕ) (s c η : ℝ) (hs : 0 ≤ s) (hc : 0 ≤ c) (hsc : s^2+c^2=1)
    (hj : ∀ r : Fin (n+3) → V, (∀ y, dot (r y) (r y)=1) →
      (∀ y, y ≠ 0 → c ≤ |dot (r 0) (r y)|) →
      (∃ y, y ≠ 0 ∧ |dot (r 0) (r y)|=c) → JM η r) :
    η*(1+2*s) ≤ 1+s := by
  let r := family n s c
  have h0 : r 0=axis 0 1 := by simp [r,family]
  have h1 : r 1=axis s c := by simp [r,family]
  have h2 : r 2=axis (-s) c := by
    have e : 2 % (n+3)=2 := Nat.mod_eq_of_lt (by omega)
    simp [r,family,e]
  have h (y) : dot (r y) (r y)=1 := by
    unfold r family
    split
    · rw [axes]; norm_num
    split <;> rw [axes] <;> nlinarith
  have hd (y) (hy : y ≠ 0) : |dot (r 0) (r y)|=c := by
    have hne : y.val ≠ 0 := fun e => hy (Fin.ext e)
    rw [h0]
    simp only [r,family,ite_eq_right hne]
    split <;> rw [axes] <;> simp [abs_of_nonneg hc]
  obtain ⟨A,ha,hb⟩ := common r η h (hj r h (fun y hy => (hd y hy).ge)
    ⟨1,one_ne_zero,hd 1 one_ne_zero⟩)
  rw [h0] at ha
  have hl := hb 1 (axis (-c) s) (by rw [axes];nlinarith) (by rw [h1,axes];ring)
  have hr := hb 2 (axis c s) (by rw [axes];nlinarith) (by rw [h2,axes];ring)
  linarith only [hl,hr,cancel A s c,mul_le_mul_of_nonneg_left ha hs]

end
end Loss
