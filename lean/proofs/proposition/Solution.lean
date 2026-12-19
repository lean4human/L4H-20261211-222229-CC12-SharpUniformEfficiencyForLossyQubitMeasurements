import Target
import Sharp

theorem wishpool_solution : wishpool_target_prop := by
  intro n θ η h0 h1 hη hu
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hc := Real.cos_nonneg_of_mem_Icc (show θ ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],h1⟩)
  have hsc := Real.sin_sq_add_cos_sq θ
  rw [le_div_iff₀ (show 0 < 1+2*Real.sin θ by positivity)]
  constructor
  · intro h
    apply Loss.sharp n _ _ _ hs hc hsc
    intro r hr hd he
    apply h r (fun y => (Loss.selfDot (r y)).symm.trans (hr y)) hd he
  · intro h r hr hd _
    exact Loss.sufficient r η _ _ hη hu hc hs hsc h
      (fun y => (Loss.selfDot (r y)).trans (hr y)) hd
