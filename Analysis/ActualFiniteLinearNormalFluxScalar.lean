module
public import ActualNativeLinearClassicalFluxReadings
public import ActualFiniteNormalFluxRecoveredHolder
public import ActualFiniteOrderNormalFluxScalar

/-! FINITE LINEAR normal conormal gain from only the ORIGINAL LOCAL
scalar/vector equation and actual native graphs. The SAME H2 state and
real tangent scalars construct all mixed readings and actual H1 flux.
Literal coefficient/tangent calculus derives the recovered weak-gradient
Cr,alpha field; the true local divergence law recovers the missing normal
row and constructs ONE compact C(r+1),alpha SCALAR. No Q/row/differentiated
PDE certificate or unknown Hessian premise.
Codex AI; attributed reviewed actual native
product, weak uniqueness, mixed graph symmetry and finite scalar
reflection are reused. The inner summation derivative is j, not i. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => EuclideanSpace ℝ (Fin (m+1))
local notation "Ω" => HalfSpace.upper (m+1)

theorem exists_actual_finite_linear_normal_flux_scalar
    (r : ℕ) (P : X) (hP : P (Fin.last m)=0) (R : ℝ) (hR : 0<R)
    (K : Set X) (hK : IsCompact K) (hConv : Convex ℝ K)
    (hCoreK : closedBall P R∩{x | 0≤x (Fin.last m)}⊆K)
    (A : Fin (m+1) → Fin (m+1) → W^{1,∞}(Ω))
    (F : Fin (m+1) → H¹(Ω)) (U : W^{2,2}(Ω))
    (hTrace : lowerOrderCLM (by omega : 1≤2) U∈
      wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2))
    (q : DerivLp (m+1) 2 Ω)
    (hWeak : ∀ V : H10SpaceOn (m+1) Ω,
      (∀ᵐ x ∂domainMeasure (m+1) Ω,x∉ball P R → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤2) U,hTrace⟩ V=
        (∑ i,⟪wkpBaseCoordinateCLM (F i),derivCoordCLM i V⟫_ℝ)+⟪q,baseCoordCLM V⟫_ℝ)
    (aij : Fin (m+1) → Fin (m+1) → X → ℝ)
    (fi θ : Fin (m+1) → X → ℝ) (q0 w : X → ℝ) (G : X → X)
    (hA : ∀ i j,ContDiff ℝ (r+1) (aij i j))
    (hF : ∀ i,ContDiff ℝ (r+1) (fi i))
    (hq : ContDiff ℝ r q0) (hw : ContDiff ℝ 1 w) (hG : ContDiff ℝ r G)
    (hθ : ∀ t,t≠Fin.last m → ContDiff ℝ (r+1) (θ t))
    (hAB : ∀ i j,(wkpBaseCoordinateCLM (A i j) : X → ℝ)
      =ᵐ[domainMeasure (m+1) (Ω∩ball P R)] aij i j)
    (hFB : ∀ i,(wkpBaseCoordinateCLM (F i) : X → ℝ)
      =ᵐ[domainMeasure (m+1) (Ω∩ball P R)] fi i)
    (hUB : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) U) : X → ℝ)
      =ᵐ[domainMeasure (m+1) (Ω∩ball P R)] w)
    (hQ : (q : X → ℝ)=ᵐ[domainMeasure (m+1) (Ω∩ball P R)] q0)
    (hGRead : EqOn G (gradient w) K)
    (hθRead : ∀ t,t≠Fin.last m → EqOn (θ t) (fun x => gradient w x t) K)
    (CA CF Cq CG Cθ α : ℝ≥0) (hα : 0<α) (hα1 : α<1)
    (hATop : ∀ i j,HolderOnWith CA α (iteratedFDeriv ℝ (r+1) (aij i j)) K)
    (hFTop : ∀ i,HolderOnWith CF α (iteratedFDeriv ℝ (r+1) (fi i)) K)
    (hqTop : HolderOnWith Cq α (iteratedFDeriv ℝ r q0) K)
    (hGTop : HolderOnWith CG α (iteratedFDeriv ℝ r G) K)
    (hθTop : ∀ t,t≠Fin.last m → HolderOnWith Cθ α
      (iteratedFDeriv ℝ (r+1) (θ t)) K) :
    ∃ (Z : X → ℝ) (CZ : ℝ≥0) (M : ℝ),
      ContDiff ℝ (r+1) Z ∧ HasCompactSupport Z ∧ tsupport Z⊆ball P (R/8) ∧
      HolderWith CZ α (iteratedFDeriv ℝ (r+1) Z) ∧
      EqOn Z (fun x => (∑ j,aij (Fin.last m) j x*gradient w x j)-fi (Fin.last m) x)
        (closedBall P (R/32)∩{x | 0≤x (Fin.last m)}) ∧
      0≤M ∧ ∀ j≤r+1,∀ x,‖iteratedFDeriv ℝ j Z x‖≤M := by
  classical
  let D : Set X := Ω∩ball P R
  have hD : IsOpen D := (HalfSpace.isOpen_upper (m+1)).inter isOpen_ball
  have hDK : D⊆K := fun x hx =>
    hCoreK ⟨ball_subset_closedBall hx.2,(show 0≤x (Fin.last m) from le_of_lt hx.1)⟩
  have hWeakD : ∀ V : H10SpaceOn (m+1) Ω,
      (∀ᵐ x ∂domainMeasure (m+1) Ω,x∉D → baseCoordCLM V x=0) →
      variableCoeffForm
        (multiplicationCoefficientOperator (fun i j => wkpBaseCoordinateCLM (A i j)))
        ⟨lowerOrderCLM (by omega : 1≤2) U,hTrace⟩ V=
        (∑ i,⟪wkpBaseCoordinateCLM (F i),derivCoordCLM i V⟫_ℝ)+⟪q,baseCoordCLM V⟫_ℝ := by
    intro V hV
    apply hWeak V
    filter_upwards [hV] with x hx
    intro hn
    exact hx (fun hd => hn hd.2)
  obtain ⟨Q,hQB,hQD,hQLawD⟩ :=
    exists_actual_native_linear_H1_flux_classical_rows_local_equation
      (HalfSpace.isOpen_upper (m+1)) hD inter_subset_left (Fin.last m)
      A F U hTrace q hWeakD aij fi θ w G
      (fun i j => (hA i j).of_le (by simp)) (fun i => (hF i).of_le (by simp))
      hw (fun t ht => (hθ t ht).of_le (by simp)) hAB hFB hUB
      (fun x hx => hGRead (hDK hx)) (fun t ht x hx => hθRead t ht (hDK hx))
  have hQLaw : ∀ V : H10SpaceOn (m+1) Ω,
      (∀ᵐ x ∂domainMeasure (m+1) Ω,x∉ball P R → baseCoordCLM V x=0) →
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ)=⟪q,baseCoordCLM V⟫_ℝ := by
    intro V hV
    apply hQLawD V
    filter_upwards [hV,ae_restrict_mem (HalfSpace.isOpen_upper (m+1)).measurableSet]
      with x hx hxΩ
    intro hnD
    apply hx
    intro hb
    exact hnD ⟨hxΩ,hb⟩
  let H := actualFiniteLinearFluxTangentRow aij fi G θ
  obtain ⟨CH,hHC⟩ := exists_actual_finite_linear_tangent_flux_rows_holder
    r (Fin.last m) K hK hConv aij fi G θ hA hF hG hθ
      CA CF CG Cθ α hα1.le hATop hFTop hGTop hθTop
  obtain ⟨hRecovered,hRecoveredTop⟩ :=
    actual_finite_normal_flux_recovered_vector_holder r (Fin.last m) K q0 H
      hq (fun t ht i => (hHC t ht i).1) Cq CH α hqTop
        (fun t ht i => (hHC t ht i).2)
  let v : X → ℝ := fun x => (∑ j,aij (Fin.last m) j x*G x j)-fi (Fin.last m) x
  have hGC : ∀ j,Continuous (fun x => G x j) := by
    intro j
    exact (PiLp.continuous_apply (p := 2) (β := fun _ : Fin (m+1) => ℝ) j).comp hG.continuous
  have hv : Continuous v :=
    (continuous_finsetSum _ (fun j _ => (hA (Fin.last m) j).continuous.mul (hGC j))).sub
      (hF (Fin.last m)).continuous
  have hBaseV : (wkpBaseCoordinateCLM (Q (Fin.last m)) : X → ℝ)
      =ᵐ[domainMeasure (m+1) D] v := by
    filter_upwards [hQB (Fin.last m),ae_restrict_mem hD.measurableSet] with x hx hxd
    simpa only [v,hGRead (hDK hxd)] using hx
  obtain ⟨Z,CZ,M,hZ,hZc,hZS,hZTop,hZV,hZG,hM,hBounds⟩ :=
    exists_actual_ambient_finite_order_normal_flux_scalar r P hP R hR Q q hQLaw
      v q0 hv hq.continuous hBaseV hQ H
        (fun t ht i => (hHC t ht i).1.continuous) hQD hRecovered
        (((m+1 : ℕ) : ℝ≥0)*(Cq+((m+1 : ℕ) : ℝ≥0)*CH+CH))
        α hα hα1 (hRecoveredTop.mono hCoreK)
  have hSmallK : closedBall P (R/32)∩{x | 0≤x (Fin.last m)}⊆K := by
    intro x hx
    apply hCoreK
    refine ⟨?_,hx.2⟩
    have hd : dist x P≤R/32 := hx.1
    change dist x P≤R
    linarith only [hd,hR]
  refine ⟨Z,CZ,M,hZ,hZc,hZS,hZTop,?_,hM,hBounds⟩
  intro x hx
  simpa only [v,hGRead (hSmallK hx)] using hZV hx

end WeightedCalderon.CriticalRegularity
