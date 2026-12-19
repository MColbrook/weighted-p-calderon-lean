module
public import ActualTangentialFluxClassicalReadout
public import ActualNativeNormalFluxBoundaryScalar
/-! Actual closed-face C1 Holder normal flux from the genuine weak equation and
the SAME actual smooth joint flux/tangent-gradient fields. All missing Holder
row budgets and all global continuous scalar readings are CONSTRUCTED on the
actual compact window. Tietze extends already continuous scalar VALUES only;
native weak derivatives and mollification prove the scalar jet. No arbitrary
vector extension is asserted to be a gradient.
The actual Q/base/tangent chain readings remain explicit graph inputs, supplied
by the independently reviewed original native chart-flux construction.
Attributed PDEAtlas/Mathlib and project actual chain/Holder/scalar proofs reused;
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 14000000
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_actual_compact_joint_normal_flux_C1_scalar
    (P : X) (hP : P (Fin.last m)=0) {R : ℝ} (hR : 0 < R)
    (B : X × X → X) (O : Set (X × X))
    (hO : IsOpen O) (hB : ContDiffOn ℝ ∞ B O) (hB0 : B 0=0)
    (K : Set X) (hK : IsCompact K) (hConv : Convex ℝ K)
    (hClosureK : closure (HalfSpace.upper (m+1)∩ball P R) ⊆ K)
    (w fClass : X → ℝ) (θ : Fin (m+1) → X → ℝ)
    (Cw Cθ CF β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hGw : HolderOnWith Cw β (gradient w) K)
    (hGθ : ∀ k,k ≠ Fin.last m → HolderOnWith Cθ β (gradient (θ k)) K)
    (hFClass : HolderOnWith CF β fClass K)
    (hRange : ∀ y ∈ K,(y,gradient w y) ∈ O)
    (Q : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (f : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hWeak : ∀ V : Wkp0SpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∉ ball P R → baseCoordCLM V x=0) →
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ)=⟪f,baseCoordCLM V⟫_ℝ)
    (hBase : (wkpBaseCoordinateCLM (Q (Fin.last m)) : X → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P R)]
        fun y => B (y,gradient w y) (Fin.last m))
    (hF : (f : X → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P R)] fClass)
    (hTangent : ∀ k,k ≠ Fin.last m → ∀ i,
      (wkpCoordinateCLM (singleDerivIndex (m+1) k) (Q i) : X → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P R)] fun y =>
          fderiv ℝ B (y,gradient w y) (EuclideanSpace.single k 1,gradient (θ k) y) i) :
    ∃ (Z : X → ℝ) (C : ℝ≥0),
      ContDiff ℝ 1 Z ∧ HolderWith C β (fderiv ℝ Z) ∧
      EqOn Z (fun y => B (y,gradient w y) (Fin.last m))
        (closedBall P (R/8)∩{x | 0 ≤ x (Fin.last m)}) := by
  classical
  let D := HalfSpace.upper (m+1)∩ball P R
  have hD : IsOpen D := (HalfSpace.isOpen_upper (m+1)).inter isOpen_ball
  have hDK : D ⊆ K := subset_closure.trans hClosureK
  let raw (k i : Fin (m+1)) (y : X) :=
    fderiv ℝ B (y,gradient w y) (EuclideanSpace.single k 1,gradient (θ k) y) i
  have hEach : ∀ k,∃ C : ℝ≥0,k ≠ Fin.last m → ∀ i,HolderOnWith C β (raw k i) K := by
    intro k
    by_cases hk : k=Fin.last m
    · exact ⟨0,fun hn => False.elim (hn hk)⟩
    · obtain ⟨C,hC⟩ := exists_actual_joint_flux_tangential_rows_holder B O hO hB hB0
        K hK hConv w (θ k) Cw Cθ β hβ0 hβ1.le hGw (hGθ k hk) hRange k
      exact ⟨C,fun _ => hC⟩
  choose rowC hRowC using hEach
  let CH : ℝ≥0 := ∑ k,rowC k
  have hRawHolder : ∀ k,k ≠ Fin.last m → ∀ i,HolderOnWith CH β (raw k i) K := by
    intro k hk i
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    have hxy : ‖raw k i x-raw k i y‖ ≤ (rowC k : ℝ)*dist x y^(β : ℝ) := by
      simpa only [dist_eq_norm] using (hRowC k hk i).dist_le hx hy
    have hCk : rowC k ≤ CH := Finset.single_le_sum (fun j hj => (by positivity : (0 : ℝ≥0) ≤ rowC j)) (Finset.mem_univ k)
    have hCkR : (rowC k : ℝ) ≤ (CH : ℝ) := by exact_mod_cast hCk
    exact hxy.trans (mul_le_mul_of_nonneg_right hCkR (Real.rpow_nonneg dist_nonneg _))
  have hExt : ∀ k i,∃ g : X → ℝ,Continuous g ∧
      (k ≠ Fin.last m → EqOn g (raw k i) K) := by
    intro k i
    by_cases hk : k=Fin.last m
    · refine ⟨0,continuous_const,?_⟩
      intro hn
      exact False.elim (hn hk)
    · obtain ⟨g,hg,heq⟩ := exists_actual_continuous_real_extension K hK.isClosed
        (raw k i) ((hRawHolder k hk i).continuousOn hβ0)
      exact ⟨g,hg,fun _ => heq⟩
  choose H hHC hHEq using hExt
  have hHHolder : ∀ k,k ≠ Fin.last m → ∀ i,HolderOnWith CH β (H k i) K := by
    intro k hk i x hx y hy
    simpa only [hHEq k i hk hx,hHEq k i hk hy] using hRawHolder k hk i x hx y hy
  have hHTangent : ∀ k,k ≠ Fin.last m → ∀ i,
      (wkpCoordinateCLM (singleDerivIndex (m+1) k) (Q i) : X → ℝ)
        =ᵐ[domainMeasure (m+1) D] H k i := by
    intro k hk i
    filter_upwards [hTangent k hk i,ae_restrict_mem hD.measurableSet] with y hy hym
    exact hy.trans (hHEq k i hk (hDK hym)).symm
  obtain ⟨CZ,hZ⟩ := exists_actual_joint_position_holder_on_compact hK hConv
    (gradient w) Cw β hβ1.le hGw
  let rawV (y : X) := B (y,gradient w y) (Fin.last m)
  have hRawV : ContinuousOn rawV K :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin (m+1) => ℝ) (Fin.last m)).comp_continuousOn
      (hB.continuousOn.comp (hZ.continuousOn hβ0) hRange)
  obtain ⟨v,hv,hvEq⟩ := exists_actual_continuous_real_extension K hK.isClosed rawV hRawV
  obtain ⟨f0,hf0,hfEq⟩ := exists_actual_continuous_real_extension K hK.isClosed fClass
    (hFClass.continuousOn hβ0)
  have hBaseV : (wkpBaseCoordinateCLM (Q (Fin.last m)) : X → ℝ)
      =ᵐ[domainMeasure (m+1) D] v := by
    filter_upwards [hBase,ae_restrict_mem hD.measurableSet] with y hy hym
    exact hy.trans (hvEq (hDK hym)).symm
  have hF0 : (f : X → ℝ)=ᵐ[domainMeasure (m+1) D] f0 := by
    filter_upwards [hF,ae_restrict_mem hD.measurableSet] with y hy hym
    exact hy.trans (hfEq (hDK hym)).symm
  have hF0Holder : HolderOnWith CF β f0 K := by
    intro x hx y hy
    simpa only [hfEq hx,hfEq hy] using hFClass x hx y hy
  obtain ⟨Z,C,hZC,hZH,hZv⟩ := exists_actual_ambient_C1_normal_flux_scalar P hP hR Q f hWeak
    v f0 hv hf0 hBaseV hF0 H (fun k hk i => hHC k i) hHTangent
      CF CH β hβ0 hβ1 (hF0Holder.mono hClosureK)
      (fun k hk i => (hHHolder k hk i).mono hClosureK)
  have hSmall : closedBall P (R/8)∩{x | 0 ≤ x (Fin.last m)} ⊆ K := by
    intro x hx
    apply hClosureK
    have hxBall : x ∈ ball P R := by
      have hd : dist x P ≤ R/8 := hx.1
      change dist x P < R
      linarith only [hd,hR]
    simpa only [inter_comm] using
      actual_open_ball_closed_upper_subset_halfball_closure P R ⟨hxBall,hx.2⟩
  refine ⟨Z,C,hZC,hZH,?_⟩
  intro x hx
  exact (hZv hx).trans (hvEq (hSmall hx))

end WeightedCalderon.CriticalRegularity
