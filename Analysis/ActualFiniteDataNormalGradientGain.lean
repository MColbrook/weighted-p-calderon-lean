module
public import ActualFiniteTangentialData
public import ActualZerothTangentialDataC1
public import ActualFiniteOrderTangentialScalarFamily
public import ActualNativeFiniteLinearNormalGradientGain
public import ActualFiniteScalarGradientHolder
/-! Finite normal-side integration for literal differentiated data.
One common radius and positive exponent are constructed from genuine
tangential scalar gains. Actual native lowering, the ORIGINAL equation,
all real lower readings, local Holder lowering and true coercivity feed
the proved native flux/normal recovery; no conormal/normal-jet certificate.
The tangential scalar hypotheses are discharged separately by the finite
analytic induction. Codex AI, reusing the attributed true finite-family,
scalar-gradient and native normal-gain proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev ENNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_actual_finite_data_gradient_gain_of_tangent_scalars
    (r : ℕ) {O K : Set X} {a : NNReal}
    (hO : IsOpen O) (hK : IsCompact K) (hConv : Convex ℝ K)
    (hKO : K⊆O) (ha : 0<a) (ha1 : a<1)
    (d : ActualFiniteTangentialData (m+1) r O K a)
    (P : X) (hP : P (Fin.last m)=0)
    {R : ℝ} (hR : 0<R) (hBall : nativeClosedUpperBall P (4*R)⊆K)
    (c : ℝ) (hc : 0<c)
    (hEll : AEUniformlyElliptic (fun i j => wkpBaseCoordinateCLM (d.A i j)) c)
    (hAnn : (wkpBaseCoordinateCLM (d.A (Fin.last m) (Fin.last m)) : X→ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] d.coeff (Fin.last m) (Fin.last m))
    (hLocal : ∀ t : Fin (m+1),t≠Fin.last m →
      ∃ (s : ℝ) (b C : NNReal) (θ : X→ℝ),
        0<s ∧ 0<b ∧ b<1 ∧ ContDiff ℝ (r+1) θ ∧
        HolderWith C b (iteratedFDeriv ℝ (r+1) θ) ∧
        θ=ᵐ[domainMeasure (m+1) ((HalfSpace.upper (m+1))∩ball P s)] PDE.partialDeriv t d.value) :
    ∃ (s : ℝ) (b C : NNReal) (G : X→X),
      0<s ∧ s≤R/128 ∧ 0<b ∧ b<1 ∧ b≤a ∧
      ContDiff ℝ (r+1) G ∧
      HolderOnWith C b (iteratedFDeriv ℝ (r+1) G)
        (closedBall P s∩{x | 0≤x (Fin.last m)}) ∧
      EqOn G (gradient d.value) (closedBall P s∩{x | 0≤x (Fin.last m)}) := by
  classical
  have hw : ContDiff ℝ 1 d.value := d.value_smooth.of_le (by norm_cast;omega)
  obtain ⟨s,b,Cθ,θ,hs,hsR,hs1,hb,hb1,hba,hθ,hθTop,hθRead⟩ :=
    exists_actual_common_tangential_scalar_finite_holder_family
      (r+1) P R hR a ha d.value hw hLocal
  let L := closedBall P (2*s)∩{x : X | 0≤x (Fin.last m)}
  have hHalfClosed : IsClosed {x : X | 0≤x (Fin.last m)} :=
    isClosed_le continuous_const
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin (m+1) => ℝ) (Fin.last m))
  have hL : IsCompact L :=
    (isCompact_closedBall P (2*s)).of_isClosed_subset
      (isClosed_closedBall.inter hHalfClosed) inter_subset_left
  have hHalfConv : Convex ℝ {x : X | 0≤x (Fin.last m)} := by
    intro x hx y hy u v hu hv huv
    change 0≤(u • x+v • y) (Fin.last m)
    simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using
      add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)
  have hLConv : Convex ℝ L := (convex_closedBall P (2*s)).inter hHalfConv
  have hLK : L⊆K := by
    intro x hx
    apply hBall
    refine ⟨hx.2,?_⟩
    have hd : dist x P≤2*s := hx.1
    change dist x P<4*R
    linarith
  have hDiameter : ∀ x∈L,∀ y∈L,dist x y≤1 := by
    intro x hx y hy
    have hxD : dist x P≤2*s := hx.1
    have hyD : dist y P≤2*s := hy.1
    have ht := dist_triangle_right x y P
    linarith
  let A1 := fun i j => lowerOrderCLM (n := m+1) (k := 1) (m := r+1) (p := ∞)
    (Ω := (HalfSpace.upper (m+1))) (by omega) (d.A i j)
  let F1 := fun i => lowerOrderCLM (n := m+1) (k := 1) (m := r+1) (p := 2)
    (Ω := (HalfSpace.upper (m+1))) (by omega) (d.F i)
  let U2 := lowerOrderCLM (n := m+1) (k := 2) (m := r+2) (p := 2)
    (Ω := (HalfSpace.upper (m+1))) (by omega) d.U
  have hLow : lowerOrderCLM (by omega : 1≤2) U2=
      lowerOrderCLM (by omega : 1≤r+2) d.U := by
    apply WkpSpaceOn.ext_of_base_ae (HalfSpace.isOpen_upper (n := m+1))
    simp only [U2,wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply,
      DerivIndex.castOrder_baseIndex]
    exact ae_eq_refl _
  have hTrace2 : lowerOrderCLM (by omega : 1≤2) U2∈
      (h10SubmoduleOn (n := m+1) (Ω := (HalfSpace.upper (m+1)))).toSubmodule := hLow ▸ d.trace
  have hState : (⟨lowerOrderCLM (by omega : 1≤2) U2,hTrace2⟩ : H¹₀((HalfSpace.upper (m+1))))=
      ⟨lowerOrderCLM (by omega : 1≤r+2) d.U,d.trace⟩ := Subtype.ext hLow
  have hWeak : ∀ V : H¹₀((HalfSpace.upper (m+1))),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∉ball P (2*s) → baseCoordCLM V x=0) →
      variableCoeffForm (multiplicationCoefficientOperator
        (fun i j => wkpBaseCoordinateCLM (A1 i j)))
        ⟨lowerOrderCLM (by omega : 1≤2) U2,hTrace2⟩ V=
          (∑ i,inner ℝ (wkpBaseCoordinateCLM (F1 i)) (derivCoordCLM i V))+
            inner ℝ (wkpBaseCoordinateCLM d.f) (baseCoordCLM V) := by
    intro V _
    rw [hState]
    simpa only [A1,F1,wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply,
      DerivIndex.castOrder_baseIndex] using! d.weak V
  have hSmall : (HalfSpace.upper (m+1))∩ball P (2*s)⊆(HalfSpace.upper (m+1))∩O := by
    intro x hx
    have hClosed : x∈L := by
      refine ⟨Metric.mem_closedBall.mpr (Metric.mem_ball.mp hx.2).le,?_⟩
      have hu : 0<x (Fin.last m) := hx.1
      exact hu.le
    exact ⟨hx.1,hKO (hLK hClosed)⟩
  have hμ := domainMeasure_le (n := m+1) hSmall
  obtain ⟨hGrad,hGradTop⟩ := actual_finite_scalar_gradient_holder
    r K d.value d.value_smooth d.Cu a d.value_holder
  have hATop (i j : Fin (m+1)) : HolderOnWith d.Ca b
      (iteratedFDeriv ℝ (r+1) (d.coeff i j)) L :=
    actual_holderOn_decrease_exponent_of_diameter_le_one L _ d.Ca b a hba hDiameter
      ((d.coeff_holder i j).mono hLK)
  have hFTop (i : Fin (m+1)) : HolderOnWith d.Cf b
      (iteratedFDeriv ℝ (r+1) (d.load i)) L :=
    actual_holderOn_decrease_exponent_of_diameter_le_one L _ d.Cf b a hba hDiameter
      ((d.load_holder i).mono hLK)
  have hqTop : HolderOnWith d.Cq b (iteratedFDeriv ℝ r d.scalar) L :=
    actual_holderOn_decrease_exponent_of_diameter_le_one L _ d.Cq b a hba hDiameter
      (d.scalar_holder.mono hLK)
  have hGTop : HolderOnWith d.Cu b (iteratedFDeriv ℝ r (gradient d.value)) L :=
    actual_holderOn_decrease_exponent_of_diameter_le_one L _ d.Cu b a hba hDiameter
      (hGradTop.mono hLK)
  have hEll1 : AEUniformlyElliptic
      (fun i j => wkpBaseCoordinateCLM (A1 i j)) c := by
    simpa only [A1,wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply,
      DerivIndex.castOrder_baseIndex] using! hEll
  obtain ⟨G,C,hG,hGTopNew,hGRead⟩ :=
    exists_actual_native_finite_linear_normal_gradient_gain
      r P hP (2*s) (by positivity) L hL hLConv (subset_refl _)
      A1 F1 U2 hTrace2 (wkpBaseCoordinateCLM d.f) hWeak
      d.coeff d.load θ d.scalar d.value (gradient d.value)
      d.coeff_smooth d.load_smooth d.scalar_smooth hw hGrad hθ
      (fun i j => by
        simpa only [A1,wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply,
          DerivIndex.castOrder_baseIndex] using!
          (d.coeff_reading i j).filter_mono (ae_mono hμ))
      (fun i => by
        simpa only [F1,wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply,
          DerivIndex.castOrder_baseIndex] using!
          (d.load_reading i).filter_mono (ae_mono hμ))
      (by
        simpa only [U2,wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply,
          DerivIndex.castOrder_baseIndex] using!
          d.value_reading.filter_mono (ae_mono hμ))
      (d.scalar_reading.filter_mono (ae_mono hμ))
      (fun _ _ => rfl) hθRead d.Ca d.Cf d.Cq d.Cu Cθ b hb hb1
      hATop hFTop hqTop hGTop hθTop c hc hEll1
      (by
        simpa only [A1,wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply,
          DerivIndex.castOrder_baseIndex] using! hAnn)
  refine ⟨(2*s)/32,b,C,G,by positivity,by linarith,hb,hb1,hba,hG,hGTopNew,hGRead⟩

end WeightedCalderon.CriticalRegularity
