module

public import NativeTailTracePairing
public import NativeReferenceBoundaryCancellation

/-! The signed boundary cutoff cross term retains the true tail moment.
A genuine L2 integral estimate permits a signed test dominated by an actual
nonnegative one. The true smooth trace and |D eta| bound specialize it to
eta*D_i eta, without pretending that this signed test is nonnegative.
Completed-trace domination is derived from actual local bulk values.
No boundary representative, trace-zero or lower-energy certificate is supplied.
Codex AI; attributed native trace and L2 calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false

theorem real_L2_pair_abs_le_of_dominated_test
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (P T V W : Lp ℝ 2 μ) (C K : ℝ) (hK : 0≤K)
    (hW : ∀ᵐ x ∂μ,0≤W x)
    (hVW : ∀ᵐ x ∂μ,|V x|≤K*W x)
    (hdom : ∀ᵐ x ∂μ,W x≠0 → |P x|≤C*T x) :
    |⟪P,V⟫_ℝ|≤C*K*⟪T,W⟫_ℝ := by
  have hPV : Integrable (fun x => P x*V x) μ :=
    (Lp.memLp P).integrable_mul (Lp.memLp V)
  have hTW : Integrable (fun x => T x*W x) μ :=
    (Lp.memLp T).integrable_mul (Lp.memLp W)
  have hpair (A B : Lp ℝ 2 μ) : ⟪A,B⟫_ℝ=∫ x,A x*B x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [RCLike.inner_apply,conj_trivial]
      ring
  rw [hpair,hpair]
  calc
    _≤∫ x,|P x*V x| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => P x*V x)
    _≤∫ x,(C*K)*(T x*W x) ∂μ := by
      apply integral_mono_ae hPV.norm (hTW.const_mul (C*K))
      filter_upwards [hW,hVW,hdom] with x hw hv hd
      by_cases hz : W x=0
      · have hv0 : V x=0 := abs_nonpos_iff.mp (by simpa only [hz,mul_zero] using hv)
        simp [hv0,hz]
      · rw [Real.norm_eq_abs,abs_mul]
        have h1 := mul_le_mul_of_nonneg_left hv (abs_nonneg (P x))
        have h2 := mul_le_mul_of_nonneg_right (hd hz) (mul_nonneg hK hw)
        nlinarith only [h1,h2]
    _=(C*K)*(∫ x,T x*W x ∂μ) := by rw [integral_const_mul]

theorem native_halfspace_potential_derivative_pair_abs_le_tail_moment {m : ℕ}
    (P T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (η χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (C K : ℝ) (hC : 0≤C) (hK : 0≤K)
    (hη : ∀ x,0≤η.toFun x) (hχ : ∀ x,0≤χ.toFun x)
    (hχ1 : ∀ x,η.toFun x≠0 → χ.toFun x=1)
    (hDη : ∀ i x,|PDE.partialDeriv i η.toFun x|≤K)
    (hdom : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      χ.toFun x≠0 → |wkpBaseCoordinateCLM P x|≤C*wkpBaseCoordinateCLM T x)
    (i : Fin (m+1)) :
    let Vi := globalTestFunctionToUpperH1Linear m ⟨nativeCutoffDerivativeProduct η i,subset_univ _⟩
    let V := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩;
    |⟪trace m P,trace m Vi⟫_ℝ|≤C*K*⟪trace m T,trace m V⟫_ℝ := by
  let Vi := globalTestFunctionToUpperH1Linear m ⟨nativeCutoffDerivativeProduct η i,subset_univ _⟩
  let V := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩
  have htrace (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)) :
      (trace m (globalTestFunctionToUpperH1Linear m ⟨ψ,subset_univ _⟩) :
        EuclideanSpace ℝ (Fin m)→ℝ)=ᵐ[volume]
        fun y => ψ.toFun (joinTangentialNormal (y,0)) := by
    rw [trace_smooth]
    exact globalTestFunctionBoundaryLinear_apply_ae m ⟨ψ,subset_univ _⟩
  have htd := native_halfspace_trace_abs_domination_on_cutoff_core P T χ C hC hχ hdom
  apply real_L2_pair_abs_le_of_dominated_test volume
    (trace m P) (trace m T) (trace m Vi) (trace m V) C K hK
  · filter_upwards [htrace η] with y hy
    rw [hy]
    exact hη _
  · filter_upwards [htrace η,htrace (nativeCutoffDerivativeProduct η i)] with y hy hi
    change trace m Vi y=
      η.toFun (joinTangentialNormal (y,0))*
        PDE.partialDeriv i η.toFun (joinTangentialNormal (y,0)) at hi
    rw [hi,hy,abs_mul,abs_of_nonneg (hη (joinTangentialNormal (y,0)))]
    have hh := mul_le_mul_of_nonneg_left (hDη i (joinTangentialNormal (y,0))) (hη (joinTangentialNormal (y,0)))
    nlinarith only [hh]
  · filter_upwards [htrace η,htd] with y hy hd
    intro hv
    have hηy : η.toFun (joinTangentialNormal (y,0))≠0 := by
      intro hz
      exact hv (hy.trans hz)
    apply hd
    rw [hχ1 _ hηy]
    exact one_ne_zero

end WeightedCalderon.CriticalRegularity
