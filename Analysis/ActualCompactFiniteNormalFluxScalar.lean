module
public import ActualFiniteJointTangentialFluxRows
public import ActualFiniteNormalFluxRecoveredHolder
public import ActualFiniteOrderNormalFluxScalar

/-! GENUINE compact finite-order normal-flux gain from the SAME native H1
flux and ORIGINAL LOCAL divergence equation. Actual scalar source, normal
base and every tangent-row Ck/top-Holder reading are CONSTRUCTED from a
jointly smooth flux/source, actual Ck gradient reading G and REAL tangent
scalars theta C(k+1) with their ACTUAL top jets. Riesz/curry derives their
gradient jets; no unknown Hessian/row-field regularity certificate.
True weak PDE recovers the missing normal derivative, then a real compact
C(k+1),alpha SCALAR is constructed, same a. Codex AI
Codex AI; attributed reviewed native PDE/true scalar
reflection, Root compact joint readings and actual finite calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_actual_compact_finite_joint_normal_flux_scalar
    (k : ℕ) (P : X) (hP : P (Fin.last m)=0) (R : ℝ) (hR : 0<R)
    (K : Set X) (hK : IsCompact K) (hConv : Convex ℝ K)
    (hCoreK : closedBall P R∩{x | 0≤x (Fin.last m)}⊆K)
    (w : X → ℝ) (G : X → X) (hG : ContDiff ℝ k G)
    (hGAgree : EqOn G (gradient w) K)
    (θ : Fin (m+1) → X → ℝ)
    (hθ : ∀ j,j≠Fin.last m → ContDiff ℝ (k+1) (θ j))
    (CG Cθ a : ℝ≥0) (ha0 : 0<a) (ha1 : a<1)
    (hGTop : HolderOnWith CG a (iteratedFDeriv ℝ k G) K)
    (hθTop : ∀ j,j≠Fin.last m →
      HolderOnWith Cθ a (iteratedFDeriv ℝ (k+1) (θ j)) K)
    (B : X × X → X) (fJoint : X × X → ℝ) (O : Set (X × X))
    (hO : IsOpen O) (hB : ContDiffOn ℝ ∞ B O)
    (hfJoint : ContDiffOn ℝ ∞ fJoint O) (hRange : ∀ y∈K,(y,G y)∈O)
    (Q : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (f : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hWeak : ∀ V : Wkp0SpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∉ball P R → baseCoordCLM V x=0) →
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ)=⟪f,baseCoordCLM V⟫_ℝ)
    (hBase : (wkpBaseCoordinateCLM (Q (Fin.last m)) : X → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P R)]
        fun y => B (y,gradient w y) (Fin.last m))
    (hF : (f : X → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P R)]
        fun y => fJoint (y,gradient w y))
    (hTangent : ∀ j,j≠Fin.last m → ∀ i,
      (wkpCoordinateCLM (singleDerivIndex (m+1) j) (Q i) : X → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P R)]
          fun y => fderiv ℝ B (y,gradient w y)
            (EuclideanSpace.single j 1,gradient (θ j) y) i) :
    ∃ (Z : X → ℝ) (A : ℝ≥0) (M : ℝ),
      ContDiff ℝ (k+1) Z ∧ HasCompactSupport Z ∧
      tsupport Z⊆ball P (R/8) ∧ HolderWith A a (iteratedFDeriv ℝ (k+1) Z) ∧
      EqOn Z (fun y => B (y,gradient w y) (Fin.last m))
        (closedBall P (R/32)∩{x | 0≤x (Fin.last m)}) ∧
      0≤M ∧ ∀ j≤k+1,∀ x,‖iteratedFDeriv ℝ j Z x‖≤M := by
  classical
  let D : Set X := HalfSpace.upper (m+1)∩ball P R
  have hD : IsOpen D := (HalfSpace.isOpen_upper (m+1)).inter isOpen_ball
  have hDK : D⊆K :=
    fun x hx => hCoreK ⟨ball_subset_closedBall hx.2,(show 0≤x (Fin.last m) from le_of_lt hx.1)⟩
  obtain ⟨MI,CI,hICap,hITop⟩ :=
    exists_actual_Ck_succ_compact_convex_jet_holder_budgets k K hK hConv
      (fun y : X => y) (contDiff_id : ContDiff ℝ (k+1) (fun y : X => y)) a ha1.le
  let param : X → X × X := fun y => (y,G y)
  have hParam : ContDiff ℝ k param := contDiff_id.prodMk hG
  have hParamTop := actual_holder_iteratedFDeriv_product k K (fun y : X => y) G
    contDiff_id hG CI CG a (hITop k le_rfl) hGTop
  have hBNormal : ContDiffOn ℝ ∞ (fun q => B q (Fin.last m)) O := by
    have hCoord : ContDiff ℝ ∞ (fun z : X => z (Fin.last m)) := contDiff_piLp_apply 2
    intro q hq
    exact hCoord.contDiffAt.comp_contDiffWithinAt q (hB q hq)
  obtain ⟨v,Cv,Vv,hv,hvTop,hVv,hKVv,hMapsVv,hvEq⟩ :=
    exists_actual_finite_holder_joint_scalar_reading_on_compact
      k K hK hConv param hParam (CI+CG) a ha0 ha1.le hParamTop
        (fun q => B q (Fin.last m)) O hO hBNormal hRange
  obtain ⟨f0,Cf,Vf,hf0,hf0Top,hVf,hKVf,hMapsVf,hf0Eq⟩ :=
    exists_actual_finite_holder_joint_scalar_reading_on_compact
      k K hK hConv param hParam (CI+CG) a ha0 ha1.le hParamTop
        fJoint O hO hfJoint hRange
  obtain ⟨H,CH,hRows⟩ :=
    exists_actual_finite_tangent_scalar_flux_row_family
      k (Fin.last m) K hK hConv G hG θ hθ CG Cθ a ha0 ha1.le hGTop hθTop
        B O hO hB hRange
  have hVRead : EqOn v (fun y => B (y,gradient w y) (Fin.last m)) K := by
    intro y hy
    simpa only [Function.comp_def,param,hGAgree hy] using hvEq (hKVv hy)
  have hFRead : EqOn f0 (fun y => fJoint (y,gradient w y)) K := by
    intro y hy
    simpa only [Function.comp_def,param,hGAgree hy] using hf0Eq (hKVf hy)
  have hHRead : ∀ j,j≠Fin.last m → ∀ i,EqOn (H j i)
      (fun y => fderiv ℝ B (y,gradient w y)
        (EuclideanSpace.single j 1,gradient (θ j) y) i) K := by
    intro j hj i y hy
    simpa only [hGAgree hy] using (hRows j hj i).2.2 hy
  have hBaseV : (wkpBaseCoordinateCLM (Q (Fin.last m)) : X → ℝ)
      =ᵐ[domainMeasure (m+1) D] v := by
    filter_upwards [hBase,ae_restrict_mem hD.measurableSet] with y hy hym
    exact hy.trans (hVRead (hDK hym)).symm
  have hF0 : (f : X → ℝ)=ᵐ[domainMeasure (m+1) D] f0 := by
    filter_upwards [hF,ae_restrict_mem hD.measurableSet] with y hy hym
    exact hy.trans (hFRead (hDK hym)).symm
  have hTangential : ∀ j,j≠Fin.last m → ∀ i,
      (wkpCoordinateCLM (singleDerivIndex (m+1) j) (Q i) : X → ℝ)
        =ᵐ[domainMeasure (m+1) D] H j i := by
    intro j hj i
    filter_upwards [hTangent j hj i,ae_restrict_mem hD.measurableSet] with y hy hym
    exact hy.trans (hHRead j hj i (hDK hym)).symm
  let CG0 : ℝ≥0 := ((m+1 : ℕ) : ℝ≥0)*(Cf+((m+1 : ℕ) : ℝ≥0)*CH+CH)
  obtain ⟨hRecovered,hRecoveredTop⟩ :=
    actual_finite_normal_flux_recovered_vector_holder k (Fin.last m) K f0 H hf0
      (fun j hj i => (hRows j hj i).1) Cf CH a hf0Top
      (fun j hj i => (hRows j hj i).2.1)
  obtain ⟨Z,A,M,hZ,hZc,hZSupport,hZTop,hZv,hZG,hM,hBounds⟩ :=
    exists_actual_ambient_finite_order_normal_flux_scalar k P hP R hR Q f hWeak
      v f0 hv.continuous hf0.continuous hBaseV hF0 H
        (fun j hj i => (hRows j hj i).1.continuous) hTangential
        hRecovered CG0 a ha0 ha1 (hRecoveredTop.mono hCoreK)
  have hSmallK : closedBall P (R/32)∩{x | 0≤x (Fin.last m)}⊆K := by
    intro x hx
    apply hCoreK
    refine ⟨?_,hx.2⟩
    have hd : dist x P≤R/32 := hx.1
    change dist x P≤R
    linarith only [hd,hR]
  exact ⟨Z,A,M,hZ,hZc,hZSupport,hZTop,
    (fun y hy => (hZv hy).trans (hVRead (hSmallK hy))),hM,hBounds⟩

end WeightedCalderon.CriticalRegularity
