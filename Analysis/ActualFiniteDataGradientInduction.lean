module
public import ActualZerothDataGradientGain
public import ActualFiniteTangentialDataStep
public import ActualLocalScalarGainOfGradientHolder
/-! Genuine finite linear boundary induction for the literal actual data.
The base gain is derived from the weak equation. At the successor, each
actual differentiated state/load is CONSTRUCTED, the lower-order
induction is applied, and true scalar derivative uniqueness/reflection
constructs the required higher tangent scalar. The native normal flux
then recovers the full next gradient. No desired tangent, conormal,
Hessian or next regularity is an input. Codex AI; attributed actual
native commutator, boundary Campanato, scalar extension and normal
flux proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev ENNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_actual_finite_data_gradient_gain
    (r : ℕ)
    {O K : Set X} {a : NNReal}
    (hO : IsOpen O) (hK : IsCompact K) (hConv : Convex ℝ K)
    (hKO : K⊆O) (ha : 0<a) (ha1 : a<1)
    (d : ActualFiniteTangentialData (m+1) r O K a)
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
      ContDiff ℝ (r+1) G ∧
      HolderOnWith C b (iteratedFDeriv ℝ (r+1) G)
        (closedBall P s∩{x | 0≤x (Fin.last m)}) ∧
      EqOn G (gradient d.value) (closedBall P s∩{x | 0≤x (Fin.last m)}) := by
  induction r with
  | zero =>
    exact exists_actual_zeroth_data_gradient_gain
      hO hK hConv hKO ha ha1 d P hP hR hBall hPos c hc hEll hAnn
  | succ r ih =>
    apply exists_actual_finite_data_gradient_gain_of_tangent_scalars
      (r+1) hO hK hConv hKO ha ha1 d P hP hR hBall c hc hEll hAnn
    intro t ht
    obtain ⟨e,hA,hU,hCoeff,hValue,hLoad,hf,hScalar⟩ :=
      exists_actual_finite_tangential_data_step hO hK hConv ha1.le d t ht
    have hPosE : ∀ x∈K,Matrix.PosDef (fun i j => e.coeff i j x) := by
      rw [hCoeff]
      exact hPos
    have hEllE : AEUniformlyElliptic
        (fun i j => wkpBaseCoordinateCLM (e.A i j)) c := by
      rw [hA]
      simpa only [wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply,
        DerivIndex.castOrder_baseIndex] using! hEll
    have hAnnE : (wkpBaseCoordinateCLM (e.A (Fin.last m) (Fin.last m)) : X→ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
          e.coeff (Fin.last m) (Fin.last m) := by
      rw [hA,hCoeff]
      simpa only [wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply,
        DerivIndex.castOrder_baseIndex] using! hAnn
    obtain ⟨s,b,C,G,hs,hsR,hb,hb1,hba,hG,hGTop,hGRead⟩ :=
      ih e hPosE hEllE hAnnE
    have hw : ContDiff ℝ 1 e.value := e.value_smooth.of_le (by norm_cast;omega)
    obtain ⟨δ,Cθ,θ,hδ,hθ,hθc,hθTop,hθRead⟩ :=
      exists_actual_local_scalar_gain_of_gradient_holder
        (Fin.last m) (r+1) P hP s hs e.value hw G hG C b hb1.le hGTop hGRead
    refine ⟨δ,b,Cθ,θ,hδ,hb,hb1,hθ,hθTop,?_⟩
    filter_upwards [ae_restrict_mem
      ((HalfSpace.isOpen_upper (n := m+1)).inter isOpen_ball).measurableSet]
      with x hx
    have hHalf : 0≤x (Fin.last m) := by
      have hu : 0<x (Fin.last m) := hx.1
      exact hu.le
    exact (hθRead ⟨hx.2,hHalf⟩).trans (congrFun hValue x)

end WeightedCalderon.CriticalRegularity
