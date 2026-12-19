module
public import NormalLogChartGeometry
public import Proof.CalderonN.SphereFrame
import Mathlib.Tactic

/-! A genuine jointly smooth inverse in framed normal coordinates, derived
from the same actual exponential-map witness. The physical room is constructed;
no inverse, coordinate or Green certificate is an input.
New assembly: Codex AI. Pinned OpenAICalderon (BSD-3-Clause)
normal inverse and frame algebra, and Mathlib (Apache-2.0), are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter Metric CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n] [Nontrivial (Fin n)]

def normalLogInverseCoordinates (g : MetricField n) (e : Frame n)
    (V : X n × X n → X n) (p : X n × X n) : X n :=
  frameCoordinates g p.2 (e p.2) (V p)

theorem contDiffOn_normalLogInverseCoordinates
    (g : MetricField n) (hg : ∀ i j, ContDiff ℝ ∞ (fun q => g q i j))
    (e : Frame n) (he : ∀ i, ContDiff ℝ ∞ (fun q => e q i))
    (D : Set (X n × X n)) (V : X n × X n → X n)
    (hV : ContDiffOn ℝ ∞ V D) :
    ContDiffOn ℝ ∞ (normalLogInverseCoordinates g e V) D := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  change ContDiffOn ℝ ∞
    (fun p : X n × X n => ∑ k, ∑ l, g p.2 k l * V p k * e p.2 i l) D
  have hproj (k : I n) :
      ContDiff ℝ ∞ (EuclideanSpace.proj k : X n →L[ℝ] ℝ) :=
    (EuclideanSpace.proj k : X n →L[ℝ] ℝ).contDiff
  exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
    ((((hg k l).comp contDiff_snd).contDiffOn.mul
      ((hproj k).contDiffOn.comp hV (fun _ _ => mem_univ _))).mul
      ((hproj l).comp ((he i).comp contDiff_snd)).contDiffOn)

theorem normalCoordinates_mono_centers
    {Y K Ω : Set (X n)} {g : MetricField n}
    {expMap : X n × X n → X n} {R : X n → ℝ}
    (hN : NormalCoordinates K Ω g expMap R) (hYK : Y ⊆ K) :
    NormalCoordinates Y Ω g expMap R := by
  rcases hN.1 with ⟨U,hU,hTube,hReg⟩
  exact ⟨⟨U,hU,fun p hp => hTube ⟨hYK hp.1,hp.2⟩,hReg⟩,
    fun q hq => hN.2 q (hYK hq)⟩

theorem normalLog_pair_diag_mem
    {Y Ω : Set (X n)} {g : MetricField n} {R : ℝ}
    {expMap : X n × X n → X n} (hR : 0 < R)
    (hN : NormalCoordinates Y Ω g expMap (fun _ => R))
    {q : X n} (hq : q ∈ Y) :
    (q,q) ∈ normalPairDomain Y g R expMap := by
  refine ⟨(q,0),⟨hq,?_⟩,?_⟩
  · change metricPair g q 0 0 < R ^ 2
    simp only [metricPair,PiLp.zero_apply,mul_zero,Finset.sum_const_zero]
    positivity
  · change (expMap (q,0),q) = (q,q)
    rw [hN.exp_zero hq]

theorem exists_normalLog_joint_inverse
    {Y Ω : Set (X n)} (hY : IsOpen Y) (g : MetricField n)
    (hg : SmoothMetric univ g)
    (e : Frame n) (he : ∀ i,ContDiff ℝ ∞ (fun q => e q i))
    (hframe : ∀ q ∈ Y,∀ i j,
      metricPair g q (e q i) (e q j) = if i = j then 1 else 0)
    {R : ℝ} (hR : 0 < R) {expMap : X n × X n → X n}
    (hN : NormalCoordinates Y Ω g expMap (fun _ => R)) :
    let D := normalPairDomain Y g R expMap
    IsOpen D ∧ D ⊆ Ω ×ˢ Y ∧
      ∃ Z : X n × X n → X n, ContDiffOn ℝ ∞ Z D ∧
        (∀ p ∈ D, ‖Z p‖ < R ∧
          normalLogChartMap e expMap p.2 (Z p) = p.1) ∧
        (∀ q ∈ Y,Z (q,q) = 0) := by
  let D := normalPairDomain Y g R expMap
  have hgY : SmoothMetric Y g :=
    ⟨fun i j => (hg.1 i j).mono (subset_univ Y),
      fun q _ => hg.2 q (mem_univ q)⟩
  obtain ⟨hD,hDsub,V,hV,hLeft,hRight⟩ :=
    exists_normal_inverse_velocity hY hgY hN
  let Z := normalLogInverseCoordinates g e V
  refine ⟨hD,hDsub,Z,
    contDiffOn_normalLogInverseCoordinates g
      (fun i j => contDiffOn_univ.mp (hg.1 i j)) e he D V hV,?_,?_⟩
  · intro p hp
    have hq : p.2 ∈ Y := (hDsub hp).2
    have hf := hframe p.2 hq
    have hv := hRight p hp
    have hnorm : ‖Z p‖ ^ 2 = metricPair g p.2 (V p) (V p) :=
      norm_frameCoordinates_sq g p.2 (V p) (e p.2) hf
    have hlt : metricPair g p.2 (V p) (V p) < R ^ 2 := hv.1.2
    refine ⟨by nlinarith [norm_nonneg (Z p)],?_⟩
    have hreconstruct : frameVector e p.2 (Z p) = V p := by
      simpa only [Z,normalLogInverseCoordinates,frameVector] using
        frameVector_frameCoordinates g p.2 (V p) (e p.2) hf
    change expMap (p.2,frameVector e p.2 (Z p)) = p.1
    rw [hreconstruct]
    exact hv.2
  · intro q hq
    have hzero : (q,(0 : X n)) ∈ normalVelocityDomain Y g R := by
      refine ⟨hq,?_⟩
      change metricPair g q 0 0 < R ^ 2
      simp only [metricPair,PiLp.zero_apply,mul_zero,Finset.sum_const_zero]
      positivity
    have hv0 := hLeft (q,0) hzero
    rw [hN.exp_zero hq] at hv0
    change frameCoordinates g q (e q) (V (q,q)) = 0
    have hv0p : V (q,q) = 0 := hv0
    rw [hv0p]
    ext i
    simp [frameCoordinates,metricPair]

end WeightedCalderon.DistributionRegularity
