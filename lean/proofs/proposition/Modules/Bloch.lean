import Mathlib

namespace Loss
open Matrix Finset
open scoped ComplexOrder
noncomputable section

abbrev V := Fin 3 → ℝ
abbrev Q := Matrix (Fin 2) (Fin 2) ℂ
def dot (x y : V) := ∑ i, x i * y i
def B (x : V) : Q :=
  !![(x 2 : ℂ), (x 0 : ℂ) - (x 1 : ℂ) * Complex.I;
     (x 0 : ℂ) + (x 1 : ℂ) * Complex.I, -(x 2 : ℂ)]
def P (x : V) : Q := (1/2:ℂ) • ((1:Q) + B x)
def effect (η : ℝ) (x : V) (b : Fin 3) : Q :=
  if b = 2 then ((1-η:ℝ):ℂ) • (1:Q) else (η:ℂ) • P (if b=0 then x else -x)
def JM {n : ℕ} (η : ℝ) (r : Fin (n+3) → V) : Prop :=
  ∃ (E : Fin 2 → Fin 3 → Fin (n+3) → Q) (W : Fin 2 → Q),
    (∀ g b y, (E g b y).PosSemidef) ∧
    (∀ y, (∑ g : Fin 2, ∑ b : Fin 3, E g b y) = (1:Q)) ∧
    (∀ g y, (∑ b : Fin 3, E g b y) = W g) ∧
    (∀ b y, (∑ g : Fin 2, E g b y) = effect η (r y) b) ∧
    (∀ g, (W g - E g 2 0).PosSemidef) ∧
    (∀ g b : Fin 2, E g b.castSucc 0 = if b=g then W g - E g 2 0 else 0)

lemma selfDot (x : V) : dot x x = ∑ i, x i^2 := by simp [dot,sq]
lemma negB (x : V) : B (-x) = -B x := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [B] <;> ring
lemma subB (x y : V) (a b : ℝ) : B (a • x - b • y) = (a:ℂ) • B x - (b:ℂ) • B y := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [B] <;> ring
lemma herm (x : V) : (B x)ᴴ = B x := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [B] <;> ring
lemma sqB (x : V) : B x * B x = (dot x x : ℂ) • (1:Q) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [B,dot,Fin.sum_univ_three,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

lemma scale {A : Q} (h : A.PosSemidef) {a : ℝ} (ha : 0 ≤ a) :
    ((a:ℂ) • A).PosSemidef := h.smul (show (0:ℂ) ≤ (a:ℂ) from Complex.nonneg_iff.mpr ⟨ha,rfl⟩)

lemma cone (a : ℝ) (x : V) (ha : 0 ≤ a) (h : dot x x ≤ a^2) :
    ((a:ℂ) • (1:Q) + B x).PosSemidef := by
  rcases ha.eq_or_lt with he|he
  · subst a
    have hx : x = 0 := by
      funext i
      rw [selfDot] at h
      have hu := single_le_sum (s:=univ) (f:=fun j => x j^2)
        (fun j _ => sq_nonneg _) (mem_univ i)
      change x i = 0
      nlinarith
    have hz : B 0 = 0 := by ext i j : 1; fin_cases i <;> fin_cases j <;> simp [B]
    simpa [hx,hz] using (PosSemidef.zero : (0:Q).PosSemidef)
  let A : Q := (a:ℂ) • (1:Q) + B x
  have hp := (posSemidef_self_mul_conjTranspose A).add
    (scale (PosSemidef.one : (1:Q).PosSemidef) (sub_nonneg.mpr h))
  have ha' : Aᴴ=A := by simp [A,herm]
  have heq : A*Aᴴ + ((a^2-dot x x:ℝ):ℂ) • (1:Q) = ((2*a:ℝ):ℂ) • A := by
    rw [ha']
    unfold A
    simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
      sqB, Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
    module
  rw [heq] at hp
  have hm := scale hp (inv_nonneg.mpr (show 0 ≤ 2*a by positivity))
  rw [smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ (by positivity),Complex.ofReal_one,one_smul] at hm
  exact hm

lemma projPos {x : V} (h : dot x x=1) : (P x).PosSemidef := by
  have he := cone 1 x (by norm_num) (by rw [h];norm_num)
  rw [Complex.ofReal_one,one_smul] at he
  simpa [P] using scale he (by norm_num : (0:ℝ) ≤ 1/2)

lemma dotNeg (x : V) : dot (-x) (-x) = dot x x := by simp [dot]

end
end Loss
