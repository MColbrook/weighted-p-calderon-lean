module
public import ActualFiniteDataNormalGradientGain
/-! Genuine base of the finite linear boundary Schauder induction.
All actual tangent scalars are CONSTRUCTED from the weak equation by
the boundary C1 theorem, then genuine native normal flux recovery
constructs the full ambient C1,Holder gradient reading. No tangent,
conormal, Hessian or next-gradient certificate is supplied. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev ENNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_actual_zeroth_data_gradient_gain
    {O K : Set X} {a : NNReal}
    (hO : IsOpen O) (hK : IsCompact K) (hConv : Convex ℝ K)
    (hKO : K⊆O) (ha : 0<a) (ha1 : a<1)
    (d : ActualFiniteTangentialData (m+1) 0 O K a)
    (P : X) (hP : P (Fin.last m)=0)
    {R : ℝ} (hR : 0<R) (hBall : nativeClosedUpperBall P (4*R)⊆K)
    (hPos : ∀ x∈K,Matrix.PosDef (fun i j => d.coeff i j x))
    (c : ℝ) (hc : 0<c)
    (hEll : AEUniformlyElliptic (fun i j => wkpBaseCoordinateCLM (d.A i j)) c)
    (hAnn : (wkpBaseCoordinateCLM (d.A (Fin.last m) (Fin.last m)) : X→ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        d.coeff (Fin.last m) (Fin.last m)) :
    ∃ (s : ℝ) (b C : NNReal) (G : X→X),
      0<s ∧ s≤R/128 ∧ 0<b ∧ b<1 ∧ b≤a ∧
      ContDiff ℝ 1 G ∧
      HolderOnWith C b (iteratedFDeriv ℝ 1 G)
        (closedBall P s∩{x | 0≤x (Fin.last m)}) ∧
      EqOn G (gradient d.value) (closedBall P s∩{x | 0≤x (Fin.last m)}) := by
  apply exists_actual_finite_data_gradient_gain_of_tangent_scalars
    0 hO hK hConv hKO ha ha1 d P hP hR hBall c hc hEll hAnn
  intro t ht
  obtain ⟨s,b,C,θ,hs,hsR,hb,hb1,hθ,hθH,hFace,hPoint⟩ :=
    exists_actual_zeroth_data_tangent_C1 hO hK hConv hKO ha ha1
      d P hP hR hBall hPos t ht
  have hTop : HolderWith C b (iteratedFDeriv ℝ 1 θ) := by
    apply holderOnWith_univ.mp
    apply (actual_holderOn_iteratedFDeriv_fderiv_iff 0 θ univ C b).mp
    exact (actual_holderOn_iteratedFDeriv_zero_iff (fderiv ℝ θ) univ C b).mpr
      (hθH.holderOnWith univ)
  have hAE : θ=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P s)]
      PDE.partialDeriv t d.value := by
    filter_upwards [ae_restrict_mem
      ((HalfSpace.isOpen_upper (n := m+1)).inter isOpen_ball).measurableSet]
      with x hx
    have hHalf : 0≤x (Fin.last m) := by
      have hu : 0<x (Fin.last m) := hx.1
      exact hu.le
    have heq := hPoint ⟨Metric.mem_closedBall.mpr (Metric.mem_ball.mp hx.2).le,hHalf⟩
    simpa only [PDE.gradient_apply_eq_partialDeriv] using heq
  exact ⟨s,b,C,θ,hs,hb,hb1,hθ,hTop,hAE⟩

end WeightedCalderon.CriticalRegularity
