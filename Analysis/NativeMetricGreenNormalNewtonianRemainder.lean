module
public import NativeMetricGreenMatrixColumnRoom
public import NormalNewtonianModelPower
public import UniformNewtonianParametrixRemainder
import Mathlib.Tactic

/-! The ORIGINAL native distribution Green scalar differs from its CONSTRUCTED
normal Newtonian model by a uniform subleading term. Original full product law,
symmetry and off-diagonal density representation are the only Green inputs.
Global metric germ, normal geometry, real residual point law, SAME-G rough
correction, all integrability and the uniform harmonic budget are constructed.
No column-L1/source/leading-asymptotic or remainder certificate is supplied.
The later metric-quadratic coefficient identification is deliberately separate.
Codex AI; all attributed native/normal/fixed-room tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric TopologicalSpace CalderonN PotentialTheory
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+3) := ⟨by omega⟩
local instance : Nontrivial (Fin (m+3)) := Fin.nontrivial_iff_two_le.mpr (by omega)
local notation "E" => X (m+3)

theorem exists_native_metric_green_normal_newtonian_remainder
    (S : Opens E) (g : MetricField (m+3)) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (by omega) S S g hg psi)=
        ∫ x,psi (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ psi : 𝓓(nativeProductDomain S S,ℝ),
      T psi=T (nativeProductTestSwap S S psi))
    (G : E×E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ))=
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun p : E×E => chartVolume g p.1*G p*chartVolume g p.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E×E))) ⊤)
    (h0 : (0 : E)∈(S : Set E)) :
    ∃ (g0 : MetricField (m+3)) (U K Ω : Set E) (expMap : E×E → E)
      (Rn t s r C : ℝ) (D : Set (E×E)) (Z : E×E → E),
      SmoothMetric univ g0 ∧ IsOpen U ∧ (0 : E)∈U ∧ U⊆(S : Set E) ∧ EqOn g0 g U ∧
      IsCompact K ∧ IsOpen Ω ∧ K⊆Ω ∧ IsCompact (closure Ω) ∧
      0<Rn ∧ ContDiff ℝ ∞ expMap ∧ NormalCoordinates K Ω g0 expMap (fun _ => Rn) ∧
      0<t ∧ t<Rn ∧ 0<s ∧ 0<r ∧ r<s ∧ 0≤C ∧
      IsOpen D ∧ ContDiffOn ℝ ∞ Z D ∧
      (closedBall (0 : E) s ×ˢ closedBall (0 : E) s⊆D) ∧
      (closedBall (0 : E) s⊆K) ∧ (closedBall (0 : E) s⊆U) ∧
      (∀ p∈closedBall (0 : E) s ×ˢ closedBall (0 : E) s,
        ‖Z p‖<t ∧ normalLogChartMap (fun q => smoothMetricFrame (g0 q))
          expMap p.2 (Z p)=p.1) ∧
      (∀ q∈closedBall (0 : E) s,Z (q,q)=0) ∧
      ∀ x∈closedBall (0 : E) r,∀ q∈closedBall (0 : E) r,x≠q →
        dist x q^(m+1)*‖G (x,q)-fundamentalSolution (m+3) (Z (x,q))‖≤C*dist x q := by
  obtain ⟨g0,U,Rc,Cg,hg0,hU,h0U,hUS,hgEq,hRc,hCg,hBU,hGPower,hColumns⟩ :=
    exists_native_metric_green_matrix_column_room S g hg T hT hSym G hG hToff h0
  let K : Set E := closedBall 0 (Rc/2)
  let Y : Set E := ball 0 (Rc/2)
  let Ω : Set E := ball 0 Rc
  have hK : IsCompact K := isCompact_closedBall _ _
  have hY : IsOpen Y := isOpen_ball
  have hYK : Y⊆K := ball_subset_closedBall
  have hΩ : IsOpen Ω := isOpen_ball
  have hKΩ : K⊆Ω := closedBall_subset_ball (half_lt_self hRc)
  have hcΩ : IsCompact (closure Ω) :=
    (isCompact_closedBall (0 : E) Rc).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
  have h0Y : (0 : E)∈Y := mem_ball_self (half_pos hRc)
  obtain ⟨Rn,expMap,t,Cn,s,Mf,D,Z,hRn,hExp,hNormal,ht,htRn,hCn,hs,hMf,hD,hZ,
    hRoom,hPhysical,hRight,hDiag,hNormalBound,hFPower,hModels⟩ :=
    exists_normalNewtonian_common_power_parametrix g0 hg0 K Y Ω hK hY hYK
      hΩ hKΩ hcΩ 0 h0Y
  have h0B : (0 : E)∈closedBall (0 : E) s := mem_closedBall_self hs.le
  have hBsY : closedBall (0 : E) s⊆Y := by
    intro q hq
    exact (hPhysical (show (0,q)∈closedBall (0 : E) s ×ˢ closedBall (0 : E) s
      from ⟨h0B,hq⟩)).2
  have hBsK : closedBall (0 : E) s⊆K := hBsY.trans hYK
  have hYsB : Y⊆closedBall (0 : E) Rc :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hRc.le))
  have hBsU : closedBall (0 : E) s⊆U := hBsY.trans (hYsB.trans hBU)
  have hNorm : ∀ p∈closedBall (0 : E) s ×ˢ closedBall (0 : E) s,‖Z p‖≤t :=
    fun p hp => (hRight p hp).1.le.trans (half_le_self ht.le)
  have hForward := fun p hp => (hRight p hp).2
  have hDiagB : ∀ q∈closedBall (0 : E) s,Z (q,q)=0 :=
    fun q hq => hDiag q (hBsY hq)
  obtain ⟨⟨Cp,hCp,hPPower⟩,hPSmooth⟩ :=
    normalNewtonian_joint_model_power_and_smoothness g0 hg0 K Ω expMap hExp Rn hNormal
      0 s t ht.le D Z hD hZ hRoom hBsK hNorm hForward hDiagB
  let P : E×E → ℝ := fun p => fundamentalSolution (m+3) (Z p)
  let F : E×E → ℝ := normalNewtonianJointPhysicalResidual g0
    (fun q => smoothMetricFrame (g0 q)) expMap Z
  let S0 : Set E := ball 0 s
  let R : ℝ := s/2
  have hR : 0<R := half_pos hs
  have hB0S : closedBall (0 : E) R⊆S0 := closedBall_subset_ball (half_lt_self hs)
  have hB0B : closedBall (0 : E) R⊆closedBall (0 : E) s :=
    closedBall_subset_closedBall (half_le_self hs.le)
  have hS0Y : S0⊆Y := ball_subset_closedBall.trans hBsY
  have hB0Rc : closedBall (0 : E) R⊆closedBall (0 : E) Rc :=
    hB0S.trans (hS0Y.trans hYsB)
  have hRballRc : ball (0 : E) R⊆ball (0 : E) Rc :=
    ball_subset_closedBall.trans (hB0S.trans (hS0Y.trans
      (ball_subset_ball (half_le_self hRc.le))))
  have hS0S : S0⊆(S : Set E) :=
    ball_subset_closedBall.trans (hBsU.trans hUS)
  have hG0 : ContinuousOn G (OffDiagonal S0) :=
    hG.continuousOn.mono (fun p hp => ⟨hS0S hp.1,hS0S hp.2.1,hp.2.2⟩)
  have hP0 : ContinuousOn P (OffDiagonal S0) := hPSmooth.continuousOn
  let a : Fin (m+3) → Fin (m+3) → E → ℝ :=
    fun i j x => divergenceCoeff g0 x i j
  have ha (i j : Fin (m+3)) : ContDiff ℝ ∞ (a i j) :=
    contDiffOn_univ.mp (contDiffOn_divergenceCoeff hg0 i j)
  have hsym (i j : Fin (m+3)) (x : E) : a i j x=a j i x :=
    divergenceCoeff_symm hg0 (mem_univ x) i j
  have hpos (x : E) (_hx : x∈closedBall (0 : E) R) :
      Matrix.PosDef (fun i j => a i j x) :=
    divergenceMatrix_posDef g0 x (hg0.2 x (mem_univ x))
  have hGPow (x : E) (hx : x∈closedBall (0 : E) R)
      (q : E) (hq : q∈closedBall (0 : E) R) (hne : x≠q) :
      |G (x,q)|≤Cg/dist x q^(m+1) :=
    hGPower x (hB0Rc hx) q (hB0Rc hq) hne
  have hPPow (x : E) (hx : x∈closedBall (0 : E) R)
      (q : E) (hq : q∈closedBall (0 : E) R) (hne : x≠q) :
      |P (x,q)|≤Cp/dist x q^(m+1) := by
    simpa only [show (m+3)-2=m+1 by omega] using
      hPPower (x,q) ⟨hB0B hx,hB0B hq⟩ hne
  have hFPow (x : E) (hx : x∈closedBall (0 : E) R)
      (q : E) (hq : q∈closedBall (0 : E) R) (hne : x≠q) :
      |F (x,q)|≤Mf/dist x q^(m+1) := by
    simpa only [show (m+3)-2=m+1 by omega] using
      hFPower (x,q) ⟨hB0B hx,hB0B hq⟩ hne
  have hFMeas (q : E) (hq : q∈closedBall (0 : E) R) :
      AEStronglyMeasurable (fun x => F (x,q))
        (volume.restrict (closedBall (0 : E) R)) :=
    (((hModels q (hB0B hq)).2.1).integrableOn_compact_subset
      hB0S (isCompact_closedBall _ _)).aestronglyMeasurable
  have hCol (q : E) (hq : q∈closedBall (0 : E) R)
      (phi : 𝓓(⟨ball (0 : E) R,isOpen_ball⟩,ℝ)) :
      (∫ x,G (x,q)*scalarMatrixNegativeDivergence a phi x)=phi q :=
    (hColumns q (hB0Rc hq) phi phi.contDiff phi.hasCompactSupport
      (phi.tsupport_subset.trans hRballRc)).2
  have hParam (q : E) (hq : q∈closedBall (0 : E) R)
      (phi : 𝓓(⟨ball (0 : E) R,isOpen_ball⟩,ℝ)) :
      (∫ x,P (x,q)*scalarMatrixNegativeDivergence a phi x)=
        phi q+∫ x,F (x,q)*phi x :=
    ((hModels q (hB0B hq)).2.2 phi phi.contDiff phi.hasCompactSupport
      (phi.tsupport_subset.trans (ball_subset_ball (half_le_self hs.le)))).2.2
  obtain ⟨r,C,hr,hrR,hC,hBound⟩ := exists_uniform_newtonian_parametrix_remainder
    S0 R hR hB0S G P F hG0 hP0 a ha hsym hpos Cg Cp Mf hCg hCp hMf
      hGPow hPPow hFMeas hFPow hCol hParam
  refine ⟨g0,U,K,Ω,expMap,Rn,t,s,r,C,D,Z,hg0,hU,h0U,hUS,hgEq,
    hK,hΩ,hKΩ,hcΩ,hRn,hExp,hNormal,ht,htRn,hs,hr,
    hrR.trans (half_lt_self hs),hC,hD,hZ,hRoom,hBsK,hBsU,?_,hDiagB,hBound⟩
  intro p hp
  exact ⟨lt_trans (hRight p hp).1 (half_lt_self ht),(hRight p hp).2⟩

end WeightedCalderon.DistributionRegularity
