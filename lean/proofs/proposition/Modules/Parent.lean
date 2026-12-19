import Bloch

namespace Loss
open Matrix Finset
open scoped ComplexOrder
noncomputable section

def margin (x : V) (t : ℝ) := (1/2:ℂ) • ((1:Q) + (t:ℂ) • B x)
def row (η t a : ℝ) (x y : V) : Fin 3 → Q :=
  ![(((η+a)/2:ℝ):ℂ) • P y, (((η-a)/2:ℝ):ℂ) • P (-y),
    (1/2:ℂ) • (((1-η:ℝ):ℂ) • (1:Q) + B (t • x - a • y))]

lemma rowPos (η t a : ℝ) (x y : V) (hy : dot y y=1)
    (hu : η ≤ 1) (ha : |a| ≤ η)
    (hd : dot (t • x - a • y) (t • x - a • y) ≤ (1-η)^2) :
    ∀ b, (row η t a x y b).PosSemidef := by
  rcases abs_le.mp ha with ⟨hl,hh⟩
  intro b
  fin_cases b
  · exact scale (projPos hy) (show 0 ≤ (η+a)/2 by linarith)
  · exact scale (projPos (show dot (-y) (-y)=1 by rw [dotNeg,hy])) (show 0 ≤ (η-a)/2 by linarith)
  · have h := scale (cone _ _ (by linarith : 0 ≤ 1-η) hd) (by norm_num : (0:ℝ) ≤ 1/2)
    simpa [row] using h

lemma rowSum (η t a : ℝ) (x y : V) : ∑ b, row η t a x y b = margin x t := by
  simp only [Fin.sum_univ_three,row, Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,P,margin,negB,subB]
  ext i j : 1
  simp [Matrix.smul_apply]
  ring

lemma colSum (η t a : ℝ) (x y : V) (b : Fin 3) :
    row η t a x y b + row η (-t) (-a) x y b = effect η y b := by
  ext i j : 1
  fin_cases b <;> simp only [row,subB] <;> simp [effect,Matrix.smul_apply] <;> ring

lemma distance (x y : V) (hx : dot x x=1) (hy : dot y y=1) (t a : ℝ) :
    dot (t • x - a • y) (t • x - a • y) = t^2+a^2-2*t*a*dot x y := by
  simp only [dot,Fin.sum_univ_three,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at *
  linear_combination t^2*hx+a^2*hy

lemma select (x y : V) (hx : dot x x=1) (hy : dot y y=1) (t η s c : ℝ)
    (ht : 0 ≤ t) (hte : t ≤ η) (_hu : η ≤ 1) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hsc : s^2+c^2=1) (h : c ≤ |dot x y|) (he : t*s ≤ 1-η) :
    |t * dot x y| ≤ η ∧
    dot (t • x - (t*dot x y) • y) (t • x - (t*dot x y) • y) ≤ (1-η)^2 := by
  have hn : 0 ≤ dot (x - dot x y • y) (x - dot x y • y) := by rw [selfDot]; positivity
  have hh := distance x y hx hy 1 (dot x y)
  rw [one_smul] at hh
  have hb : |dot x y| ≤ 1 := by nlinarith [sq_abs (dot x y)]
  constructor
  · rw [abs_mul,abs_of_nonneg ht]
    exact (mul_le_of_le_one_right ht hb).trans hte
  rw [distance x y hx hy]
  have hk : 1-dot x y^2 ≤ s^2 := by
    nlinarith [pow_le_pow_left₀ hc h 2,sq_abs (dot x y)]
  nlinarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg t),
    pow_le_pow_left₀ (mul_nonneg ht hs) he 2]

lemma build {n : ℕ} (r : Fin (n+3) → V) (η t : ℝ) (a : Fin (n+3) → ℝ)
    (h : ∀ y, dot (r y) (r y)=1) (hu : η ≤ 1) (hz : a 0 = η)
    (ha : ∀ y, |a y| ≤ η ∧ dot (t • r 0 - a y • r y) (t • r 0 - a y • r y) ≤ (1-η)^2) :
    JM η r := by
  let E : Fin 2 → Fin 3 → Fin (n+3) → Q := fun g b y =>
    if g=0 then row η t (a y) (r 0) (r y) b else row η (-t) (-(a y)) (r 0) (r y) b
  let W : Fin 2 → Q := fun g => if g=0 then margin (r 0) t else margin (r 0) (-t)
  have hp : ∀ g b y, (E g b y).PosSemidef := by
    intro g b y
    unfold E
    split
    · exact rowPos _ _ _ _ _ (h y) hu (ha y).1 (ha y).2 b
    · apply rowPos _ _ _ _ _ (h y) hu (by rw [abs_neg];exact (ha y).1) _ b
      rw [neg_smul,neg_smul,show -(t • r 0) - -(a y • r y) = -(t • r 0 - a y • r y) by abel,dotNeg]
      exact (ha y).2
  have hw : ∀ g y, ∑ b, E g b y = W g := by
    intro g y
    by_cases hg : g=0 <;> simp [E,W,hg,rowSum]
  have hz1 : E 1 0 0 = 0 := by simp [E,row,hz]
  have hz2 : E 0 1 0 = 0 := by simp [E,row,hz]
  have hf (g : Fin 2) : W g - E g 2 0 = E g g.castSucc 0 := by
    rw [← hw g 0,Fin.sum_univ_three,add_sub_cancel_right]
    fin_cases g <;> simp [hz1,hz2]
  refine ⟨E,W,hp,?_,hw,?_,fun g => by rw [hf]; exact hp _ _ _,?_⟩
  · intro y
    simp only [Fin.sum_univ_two,hw]
    change margin _ t + margin _ (-t) = _
    unfold margin
    push_cast
    module
  · intro b y
    rw [Fin.sum_univ_two]
    exact colSum _ _ _ _ _ _
  · intro g b
    rw [hf]
    fin_cases g <;> fin_cases b <;> simp [hz1,hz2]

lemma sufficient {n : ℕ} (r : Fin (n+3) → V) (η s c : ℝ) (hη : 0 ≤ η) (hu : η ≤ 1)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hsc : s^2+c^2=1) (he : η*(1+2*s) ≤ 1+s)
    (h : ∀ y, dot (r y) (r y)=1) (hd : ∀ y, y ≠ 0 → c ≤ |dot (r 0) (r y)|) :
    JM η r := by
  let t := max (2*η-1) 0
  have ht : 0 ≤ t := le_max_right _ _
  have ht' : 2*η-1 ≤ t := le_max_left _ _
  have hte : t ≤ η := max_le (by linarith) hη
  have hts : t*s ≤ 1-η := by
    unfold t
    rw [max_mul_of_nonneg _ _ hs]
    apply max_le <;> linarith
  apply build r η t (fun y => if y=0 then η else t*dot (r 0) (r y)) h hu (by simp)
  intro y
  by_cases hy : y=0
  · subst y
    rw [ite_eq_left rfl,abs_of_nonneg hη,distance _ _ (h 0) (h 0),h]
    exact ⟨le_rfl,by nlinarith [mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ 1+t-2*η by linarith)]⟩
  · rw [ite_eq_right hy]
    exact select _ _ (h 0) (h y) t η s c ht hte hu hc hs hsc (hd y hy) hts

end
end Loss
