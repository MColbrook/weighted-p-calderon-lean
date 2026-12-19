module
public import ParametricPhysicalMetricTrial

/-! A real constructed frequency cutoff removes zero frequency while retaining
ordinary compact tangential data. Its closed support lies in the TRUE native
metric-layer base and it is EXACTLY invariant under inward frequency scaling
on the actual exterior-frequency range. These elementary properties discharge
the amplitude premise in the canonical Poisson comparison, not a desired
symbol certificate. Codex AI; actual bump germs,
compact support and norm/scaling facts are kernel checked. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.DistributionRegularity
open scoped ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

def frequencyCutoffAmplitude (χ : ContDiffBump (0 : X n))
    (ζ : X n → ℂ) (q : X n × X n) : ℂ := ((1-χ q.1 : ℝ):ℂ)*ζ q.2

theorem frequencyCutoffAmplitude_actual_support
    (O : Set (X (n+1))) (χ : ContDiffBump (0 : X n))
    (ζ : 𝓓((⊤ : TopologicalSpace.Opens (X n)),ℂ))
    (hζ : tsupport ζ.toFun⊆{y | signedLayerCoordinates (y,(0:ℝ))∈O}) :
    let K₀ := {ν : X n | χ.rIn≤‖ν‖} ×ˢ tsupport ζ.toFun
    ContDiff ℝ ∞ (frequencyCutoffAmplitude χ ζ.toFun) ∧
      IsClosed K₀ ∧ K₀⊆actualMetricLayerBase O ∧
      (∀ q∉K₀,frequencyCutoffAmplitude χ ζ.toFun q=0) ∧
      ∀ q∈K₀,q.2∈tsupport ζ.toFun := by
  dsimp only
  have ha : ContDiff ℝ ∞ (frequencyCutoffAmplitude χ ζ.toFun) :=
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.sub (χ.contDiff.comp contDiff_fst))).mul
      (ζ.contDiff.comp contDiff_snd)
  refine ⟨ha,(isClosed_le continuous_const continuous_norm).prod (isClosed_tsupport _),?_,?_,fun _ h => h.2⟩
  · intro q hq
    have hn : q.1≠0 := by
      intro hz
      have h : χ.rIn≤‖q.1‖ := hq.1
      rw [hz,norm_zero] at h
      exact (not_le_of_gt χ.rIn_pos) h
    exact ⟨by simpa only [mem_compl_iff,mem_singleton_iff] using hn,hζ hq.2⟩
  · intro q hq
    by_cases hy : q.2∈tsupport ζ.toFun
    · have hν : ¬χ.rIn≤‖q.1‖ := fun hν => hq ⟨hν,hy⟩
      have hχ : χ q.1=1 := χ.one_of_mem_closedBall (by
        simpa only [Metric.mem_closedBall,dist_zero_right] using (lt_of_not_ge hν).le)
      simp only [frequencyCutoffAmplitude,hχ,sub_self,Complex.ofReal_zero,zero_mul]
    · have hz := image_eq_zero_of_notMem_tsupport hy
      simp only [frequencyCutoffAmplitude,hz,mul_zero]

theorem frequencyCutoffAmplitude_inward_scaling
    (χ : ContDiffBump (0 : X n)) (ζ : X n → ℂ)
    (ν : X n) (hν : χ.rOut≤‖ν‖) (h : ℝ) (hh : 0<h) (hh1 : h≤1) :
    ∀ y,frequencyCutoffAmplitude χ ζ (ν,y)=
      frequencyCutoffAmplitude χ ζ (h⁻¹ • ν,y) := by
  have hInv : 1≤h⁻¹ := by
    rw [inv_eq_one_div]
    exact (le_div_iff₀ hh).mpr (by simpa only [one_mul] using hh1)
  have hScale : ‖ν‖≤‖h⁻¹ • ν‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
    exact le_mul_of_one_le_left (norm_nonneg ν) hInv
  have hχ : χ ν=0 := χ.zero_of_le_dist (by simpa only [dist_zero_right] using hν)
  have hχs : χ (h⁻¹ • ν)=0 := χ.zero_of_le_dist (by
    simpa only [dist_zero_right] using hν.trans hScale)
  intro y
  simp only [frequencyCutoffAmplitude,hχ,hχs]

end WeightedCalderon.GreenSource
