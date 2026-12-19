module
public import SobolevWeakDivergence
/-! Genuine local weak-graph compact-test pairings are integrable
on volume and add linearly. The compact test is supported in the
actual room, so no Lp representative outside its measure is read.
Codex AI; pinned weak-derivative integral reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ENNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_local_Hk_functionPairing_integrable
    {n k : ℕ} [NeZero n] (O V : TopologicalSpace.Opens (Space n))
    (hVO : (V : Set (Space n)) ⊆ (O : Set (Space n)))
    (F : WkpSpaceOn n k 2 O) (phi : SmoothTest V) :
    Integrable (fun x => baseRepresentative F x*phi x) volume := by
  let phi0 : SmoothTest (⊤ : TopologicalSpace.Opens (Space n)) :=
    ⟨(phi : Space n→ℝ),phi.contDiff,phi.hasCompactSupport,by simp⟩
  have hPhi : tsupport (phi0 : Space n→ℝ) ⊆ (O : Set (Space n)) :=
    fun x hx => hVO (phi.tsupport_subset hx)
  have hw := (F.property (baseIndex n k)).integrable_mul_testFunction phi0 hPhi
  have hi : Integrable (fun x => baseRepresentative F x*phi x)
      (volume.restrict (O : Set (Space n))) := by
    simpa only [SobolevSpace.domainMeasure,baseRepresentative,phi0] using hw
  have hIndicator : (O : Set (Space n)).indicator
      (fun x => baseRepresentative F x*phi x)=(fun x => baseRepresentative F x*phi x) := by
    funext x
    by_cases hx : x∈O
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx]
      have hz : phi x=0 := image_eq_zero_of_notMem_tsupport
        (fun ht => hx (hVO (phi.tsupport_subset ht)))
      simp only [hz,mul_zero]
  have hg := (integrable_indicator_iff O.isOpen.measurableSet).mpr hi
  simpa only [hIndicator] using hg

theorem actual_local_Hk_functionPairing_add
    {n k : ℕ} [NeZero n] (O V : TopologicalSpace.Opens (Space n))
    (hVO : (V : Set (Space n)) ⊆ (O : Set (Space n)))
    (F G : WkpSpaceOn n k 2 O) (phi : SmoothTest V) :
    functionPairing (baseRepresentative (F+G)) phi=
      functionPairing (baseRepresentative F) phi+functionPairing (baseRepresentative G) phi := by
  have hAE := baseRepresentative_add_ae F G
  have hImp : ∀ᵐ x ∂volume,x∈O →
      baseRepresentative (F+G) x=baseRepresentative F x+baseRepresentative G x :=
    (ae_restrict_iff' O.isOpen.measurableSet).mp hAE
  have hProduct : (fun x => baseRepresentative (F+G) x*phi x)=ᵐ[volume]
      (fun x => baseRepresentative F x*phi x+baseRepresentative G x*phi x) := by
    filter_upwards [hImp] with x hx
    by_cases hO : x∈O
    · rw [hx hO]
      ring
    · have hz : phi x=0 := image_eq_zero_of_notMem_tsupport
        (fun ht => hO (hVO (phi.tsupport_subset ht)))
      simp only [hz,mul_zero,zero_add]
  exact (integral_congr_ae hProduct).trans
    (integral_add (actual_local_Hk_functionPairing_integrable O V hVO F phi)
      (actual_local_Hk_functionPairing_integrable O V hVO G phi))

end WeightedCalderon.Nonlinear
end
