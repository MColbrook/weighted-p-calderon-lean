module
public import NewtonianParametrixHarmonicCorrection
public import UniformNewtonianKernelPotentialMass
public import UniformPowerKernelColumns
public import UniformMatrixHarmonicL1Room
public import ContinuousPotentialReadingBound
import Mathlib.Tactic

/-! Actual uniform subleading comparison with a point-law parametrix.
SAME-G column laws, the literal parametrix source law and true power bounds
construct the rough correction and harmonic remainder. Uniform L1 elliptic
regularity and full-support reading uniqueness give every off-pole value.
The correction is never assumed continuous or L2. All constants precede
both observation and pole. Codex AI; separately reviewed Root
Riesz/Fubini/UHL/continuous-reading proofs are attributed through imports. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric TopologicalSpace CalderonN
open scoped ContDiff Topology ENNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : NeZero (m+3) := ⟨by omega⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+3))

theorem exists_uniform_newtonian_parametrix_remainder
    (S : Set E) (R : ℝ) (hR : 0<R) (hBS : closedBall (0 : E) R⊆S)
    (G P F : E×E → ℝ)
    (hG : ContinuousOn G (OffDiagonal S)) (hP : ContinuousOn P (OffDiagonal S))
    (a : Fin (m+3) → Fin (m+3) → E → ℝ)
    (ha : ∀ i j,ContDiff ℝ ∞ (a i j)) (hs : ∀ i j x,a i j x=a j i x)
    (hp : ∀ x∈closedBall (0 : E) R,Matrix.PosDef (fun i j => a i j x))
    (Cg Cp Cf : ℝ) (hCg : 0≤Cg) (hCp : 0≤Cp) (hCf : 0≤Cf)
    (hGPow : ∀ x∈closedBall (0 : E) R,∀ q∈closedBall (0 : E) R,x≠q →
      |G (x,q)|≤Cg/dist x q^(m+1))
    (hPPow : ∀ x∈closedBall (0 : E) R,∀ q∈closedBall (0 : E) R,x≠q →
      |P (x,q)|≤Cp/dist x q^(m+1))
    (hFMeas : ∀ q∈closedBall (0 : E) R,
      AEStronglyMeasurable (fun x => F (x,q))
        (volume.restrict (closedBall (0 : E) R)))
    (hFPow : ∀ x∈closedBall (0 : E) R,∀ q∈closedBall (0 : E) R,x≠q →
      |F (x,q)|≤Cf/dist x q^(m+1))
    (hColumns : ∀ q∈closedBall (0 : E) R,
      ∀ phi : 𝓓(⟨ball (0 : E) R,isOpen_ball⟩,ℝ),
        (∫ x,G (x,q)*scalarMatrixNegativeDivergence a phi x)=phi q)
    (hParametrix : ∀ q∈closedBall (0 : E) R,
      ∀ phi : 𝓓(⟨ball (0 : E) R,isOpen_ball⟩,ℝ),
        (∫ x,P (x,q)*scalarMatrixNegativeDivergence a phi x)=
          phi q+∫ x,F (x,q)*phi x) :
    ∃ r C : ℝ,0<r ∧ r<R ∧ 0≤C ∧
      ∀ x∈closedBall (0 : E) r,∀ q∈closedBall (0 : E) r,x≠q →
        dist x q^(m+1)*‖G (x,q)-P (x,q)‖≤C*dist x q := by
  let B : Set E := closedBall 0 R
  let Ω : Opens E := ⟨ball (0 : E) R,isOpen_ball⟩
  obtain ⟨Ig,hIg,hGMass⟩ := exists_uniform_power_kernel_column_mass
    (n := m+3) (by omega) (m+1) (by omega) S R hR.le hBS G hG Cg hCg hGPow
  obtain ⟨Ip,hIp,hPMass⟩ := exists_uniform_power_kernel_column_mass
    (n := m+3) (by omega) (m+1) (by omega) S R hR.le hBS P hP Cp hCp hPPow
  obtain ⟨Cv,J,hCv,hJ,hPotential⟩ :=
    exists_uniform_newtonian_kernel_potential_mass_and_values
      S R hR.le hBS G hG Cg Cf hCg hCf hGPow
  have hΩc : IsCompact (closure (Ω : Set E)) :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
  have hpos : ∀ x∈closure (Ω : Set E),Matrix.PosDef (fun i j => a i j x) :=
    fun x hx => hp x ((closure_minimal ball_subset_closedBall isClosed_closedBall) hx)
  obtain ⟨O,r0,Ch,h0O,hOΩ,hr0,hCh,hRoom,hSmooth⟩ :=
    exists_uniform_matrix_harmonic_L1_room Ω (by omega)
      (isBounded_ball (x := (0 : E)) (r := R)) hΩc a ha hs hpos 0
      (mem_ball_self hR)
  let r : ℝ := min r0 (R/2)
  have hr : 0<r := lt_min hr0 (half_pos hR)
  have hr0' : r≤r0 := min_le_left _ _
  have hrR : r<R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hSmallB : closedBall (0 : E) r⊆B :=
    closedBall_subset_closedBall hrR.le
  have hSmallO : closedBall (0 : E) r⊆(O : Set E) :=
    (closedBall_subset_closedBall hr0').trans hRoom
  let M : ℝ := Cg*Ig+Cp*Ip+J
  have hM : 0≤M := by dsimp [M]; positivity
  let kappa : ℝ := Cg*Cf*Cv
  have hkappa : 0≤kappa := by dsimp [kappa]; positivity
  let C : ℝ := kappa+(M*Ch)*(2*r)^m
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨r,C,hr,hrR,hC,?_⟩
  intro x hx q hq hxq
  have hqB := hSmallB hq
  have hxB := hSmallB hx
  let V : E → ℝ := fun y => ∫ z in B,G (y,z)*F (z,q)
  let H : E → ℝ := fun y => G (y,q)-P (y,q)+V y
  obtain ⟨hVI,hVMass,hVPoint⟩ :=
    hPotential q hqB (fun z => F (z,q)) (hFMeas q hqB)
      (fun z hz hzq => hFPow z hz q hqB hzq)
  have hGI := (hGMass q hqB).1
  have hPI := (hPMass q hqB).1
  have hHI : IntegrableOn H B := (hGI.sub hPI).add hVI
  have hGL : LocallyIntegrableOn (fun y => G (y,q)) (Ω : Set E) :=
    (hGI.mono_set ball_subset_closedBall).locallyIntegrableOn
  have hPL : LocallyIntegrableOn (fun y => P (y,q)) (Ω : Set E) :=
    (hPI.mono_set ball_subset_closedBall).locallyIntegrableOn
  obtain ⟨hHL,hHarm⟩ := newtonian_parametrix_corrected_reading_harmonic
    (by omega) S R hR.le hBS G hG a ha (m+1) (by omega)
    Cg Cf hCg hCf hGPow hColumns q hqB (fun z => F (z,q))
    (hFMeas q hqB) (fun z hz hzq => hFPow z hz q hqB hzq)
    (fun y => P (y,q)) hPL hGL (hParametrix q hqB)
  have hHMass : (∫ y in B,‖H y‖)≤M := by
    calc
      _ ≤∫ y in B,(‖G (y,q)‖+‖P (y,q)‖)+‖V y‖ := by
        apply integral_mono_ae hHI.norm ((hGI.norm.add hPI.norm).add hVI.norm)
        filter_upwards [] with y
        change ‖G (y,q)-P (y,q)+V y‖≤(‖G (y,q)‖+‖P (y,q)‖)+‖V y‖
        exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ =(∫ y in B,‖G (y,q)‖)+(∫ y in B,‖P (y,q)‖)+(∫ y in B,‖V y‖) := by
        have hGN : IntegrableOn (fun y => ‖G (y,q)‖) B := hGI.norm
        have hPN : IntegrableOn (fun y => ‖P (y,q)‖) B := hPI.norm
        have hVN : IntegrableOn (fun y => ‖V y‖) B := hVI.norm
        have hAdd : (∫ y in B,‖G (y,q)‖+‖P (y,q)‖)=
            (∫ y in B,‖G (y,q)‖)+(∫ y in B,‖P (y,q)‖) := by
          simpa only [Pi.add_apply] using integral_add hGN hPN
        calc
          _ =(∫ y in B,‖G (y,q)‖+‖P (y,q)‖)+(∫ y in B,‖V y‖) := by
            simpa only [Pi.add_apply] using integral_add (hGN.add hPN) hVN
          _ =_ := by rw [hAdd]
      _ ≤Cg*Ig+Cp*Ip+J :=
        add_le_add (add_le_add (hGMass q hqB).2 (hPMass q hqB).2) hVMass
      _ =M := rfl
  have hHMassΩ : (∫ y in (Ω : Set E),‖H y‖)≤M :=
    (setIntegral_mono_set hHI.norm
      (Filter.Eventually.of_forall (fun y => norm_nonneg (H y)))
      (Filter.Eventually.of_forall ball_subset_closedBall)).trans hHMass
  obtain ⟨v,hv,hvPDE,hReading,hvBound⟩ :=
    hSmooth H M hM hHL (hHI.mono_set ball_subset_closedBall) hHMassΩ hHarm
  let Q : Set E := (O : Set E)\{q}
  have hQ : IsOpen Q := O.isOpen.sdiff isClosed_singleton
  have hOinB : (O : Set E)⊆B := by
    intro y hy
    exact ball_subset_closedBall (show y∈ball (0 : E) R from hOΩ hy)
  have hGrow : ContinuousOn (fun y => G (y,q)) Q :=
    hG.comp (continuous_id.prodMk continuous_const).continuousOn (by
      intro y hy
      exact ⟨hBS (hOinB hy.1),hBS hqB,
        fun h => hy.2 (mem_singleton_iff.mpr h)⟩)
  have hProw : ContinuousOn (fun y => P (y,q)) Q :=
    hP.comp (continuous_id.prodMk continuous_const).continuousOn (by
      intro y hy
      exact ⟨hBS (hOinB hy.1),hBS hqB,
        fun h => hy.2 (mem_singleton_iff.mpr h)⟩)
  have hcont : ContinuousOn (fun y => G (y,q)-P (y,q)-v y) Q :=
    (hGrow.sub hProw).sub (hv.continuousOn.mono sdiff_subset)
  have hb : ContinuousOn (fun y : E => kappa/dist y q^m) Q :=
    continuousOn_const.div (((continuous_id.dist continuous_const).pow m).continuousOn)
      (fun y hy => pow_ne_zero _ (dist_ne_zero.mpr
        (fun h => hy.2 (mem_singleton_iff.mpr h))))
  have hReadingQ : H =ᵐ[volume.restrict Q] v :=
    ae_restrict_of_ae_restrict_of_subset sdiff_subset hReading
  have hVQ : ∀ᵐ y ∂volume.restrict Q,‖V y‖≤kappa/dist y q^m := by
    filter_upwards [self_mem_ae_restrict hQ.measurableSet] with y hy
    exact (hVPoint y (hOinB hy.1)
      (fun h => hy.2 (mem_singleton_iff.mpr h))).2.1
  have hReadPoint := continuous_reading_bound_of_ae_rough_correction hQ
    (fun y => G (y,q)) (fun y => P (y,q)) v V
    (fun y => kappa/dist y q^m) hcont hb hReadingQ hVQ
  have hxQ : x∈Q := ⟨hSmallO hx,fun he => hxq (mem_singleton_iff.mp he)⟩
  have hDiff : ‖G (x,q)-P (x,q)‖≤kappa/dist x q^m+M*Ch := by
    calc
      _ ≤‖G (x,q)-P (x,q)-v x‖+‖v x‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (G (x,q)-P (x,q)-v x) (v x)
      _ ≤kappa/dist x q^m+M*Ch := add_le_add (hReadPoint x hxQ)
        (hvBound x ((closedBall_subset_closedBall hr0') hx))
  have hd : 0<dist x q := dist_pos.mpr hxq
  have hdR : dist x q≤2*r := by
    have hxnorm : dist x 0≤r := mem_closedBall.mp hx
    have hqnorm : dist 0 q≤r := by
      rw [dist_comm]
      exact mem_closedBall.mp hq
    linarith [dist_triangle x (0 : E) q]
  have hPow : dist x q^m≤(2*r)^m :=
    pow_le_pow_left₀ dist_nonneg hdR _
  have hCancel : dist x q^(m+1)*(kappa/dist x q^m)=kappa*dist x q := by
    rw [pow_succ]
    field_simp [ne_of_gt hd]
  calc
    _ ≤dist x q^(m+1)*(kappa/dist x q^m+M*Ch) :=
      mul_le_mul_of_nonneg_left hDiff (pow_nonneg dist_nonneg _)
    _ =kappa*dist x q+(M*Ch)*dist x q^m*dist x q := by
      rw [mul_add,hCancel,pow_succ]
      ring
    _ ≤kappa*dist x q+(M*Ch)*(2*r)^m*dist x q := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPow (mul_nonneg hM hCh))
          (show 0≤dist x q from dist_nonneg))
    _ =C*dist x q := by dsimp only [C]; ring

end WeightedCalderon.DistributionRegularity
