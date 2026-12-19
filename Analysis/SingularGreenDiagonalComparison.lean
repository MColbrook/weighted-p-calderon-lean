module

public import SingularGreenParametrixPairing
public import ContinuousTestSeparation

/-! Actual smooth comparison through the diagonal of the global singular
inverse kernel with the constructed local uniform Dirichlet inverse kernel.
The literal compact annular correction is jointly smooth even on the
inner diagonal; genuine compact-test duality identifies the difference
pointwise off the diagonal. The total kernel representatives have been
set to zero on the diagonal, so the theorem asserts a smooth extension
of their off-diagonal difference, not smoothness of those arbitrary
assigned diagonal values. Fixed local geometric/band data are explicit.
New proof: Codex AI. Dimension two is retained. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SingularSource
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (R : Set (Space (m+1))) (hR : IsOpen R)
    (hRreg : R ⊆ (D.carrier : Set (Space (m+1))) ∩ {y | a y ≠ 0})
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (W : TopologicalSpace.Opens (Space (m+1))) (hWR : (W : Set (Space (m+1))) ⊆ R)
    (c C δ N : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (hlo : ∀ x ∈ W, c ≤ γ x) (hhi : ∀ x ∈ W, γ x ≤ C)
    (halo : ∀ x ∈ W, δ ≤ ‖a x‖) (hahi : ∀ x ∈ W, ‖a x‖ ≤ N)
local notation "hWΩ" => hWR.trans (hRreg.trans inter_subset_left)
local notation "hWb" => D.bounded.subset hWΩ
local notation "hγW" => smoothPositiveWeight_contDiffOn_regular D γ hγ W hWΩ
local notation "haW" => haR.mono hWR
local notation "localGreen" => uniformGreenKernel (m := m) W hWb p c C δ N hp hc hC hδ hN γ a hγW haW hlo hhi halo hahi
local notation "globalGreen" => actualSingularGreenKernel D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "embed" => openTestInclusion (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1))) W hWR
local notation "reading" => actualSingularSmoothReading D hp hp2 γ a hγ haCont R hR hRreg haR

variable (χ : SmoothTest W) (B U Q : Set (Space (m+1))) (hB : IsOpen B) (hU : IsOpen U) (hQ : IsOpen Q)
    (hχone : ∀ x ∈ B, χ x = 1) (htrans : tsupport (χ : Space (m+1) → ℝ) \ B ⊆ U)
    (hUW : U ⊆ (W : Set (Space (m+1)))) (hQW : Q ⊆ (W : Set (Space (m+1)))) (hUQ : Disjoint U Q)
local notation "annularSource" => uniformGreenAnnularSource W hWb p c C δ N hp hc hC hδ hN γ a hγW haW hlo hhi halo hahi
  χ B U Q hB hU hQ hχone htrans hUW hQW hUQ
local notation "transition" => tsupport (χ : Space (m+1) → ℝ) \ B

include hB hU hQ hχone htrans hUW hQW hUQ in
 theorem actualSingularGreenKernel_eq_local_sub_correction
    (hQB : Q ⊆ B) (x y : Space (m+1)) (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x ≠ y) :
    globalGreen (x,y) = localGreen (x,y) - greenCutoffCorrection p γ a χ globalGreen localGreen transition x y := by
  let O := Q \ {y}
  have hO : IsOpen O := hQ.sdiff isClosed_singleton
  have hOQ : O ⊆ Q := sdiff_subset
  have hOΩ : O ⊆ (D.carrier : Set (Space (m+1))) := hOQ.trans (hQW.trans hWΩ)
  have hglobal : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => globalGreen (y,z)) O :=
    (actualSingularGreenKernel_smooth D hp hp2 γ a hγ haCont R hR hRreg haR).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz => ⟨hWR (hQW hy),hWR (hQW hz.1),(by simpa only [mem_singleton_iff] using hz.2 : z ≠ y).symm⟩)
  have hlocal : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => localGreen (y,z)) O :=
    (uniformGreenKernel_smooth W hWb p c C δ N hp hc hC hδ hN γ a hγW haW hlo hhi halo hahi).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz => ⟨hQW hy,hQW hz.1,(by simpa only [mem_singleton_iff] using hz.2 : z ≠ y).symm⟩)
  have hcorr : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => greenCutoffCorrection p γ a χ globalGreen localGreen transition z y) Q :=
    (actualSingularGreenCorrection_joint_contDiffOn D hp hp2 γ a hγ haCont R hR hRreg haR
      W hWR c C δ N hc hC hδ hN hlo hhi halo hahi χ B U Q hB hU hQ htrans hUW hQW hUQ).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun z hz => ⟨hz,hy⟩)
  have heq : EqOn (fun z => globalGreen (y,z))
      (fun z => localGreen (y,z) - greenCutoffCorrection p γ a χ globalGreen localGreen transition z y) O := by
    apply continuous_eq_of_compact_test_pairings D.carrier O hO hOΩ _ _ hglobal.continuousOn
      (hlocal.continuousOn.sub (hcorr.continuousOn.mono hOQ))
    intro φ
    let F : SmoothTest W := openTestInclusion W (⟨O,hO⟩ : TopologicalSpace.Opens (Space (m+1))) (hOQ.trans hQW) φ
    have hFsupp : tsupport (F : Space (m+1) → ℝ) ⊆ Q := φ.tsupport_subset.trans hOQ
    have hpair := actualSingularGreenKernel_parametrix_pairing D hp hp2 γ a hγ haCont R hR hRreg haR
      W hWR c C δ N hc hC hδ hN hlo hhi halo hahi χ B U Q hB hU hQ hχone htrans hUW hQW hUQ
      hQB y hy F hFsupp
    calc
      (∫ z, globalGreen (y,z) * φ z ∂domainMeasure D.carrier) =
          (∫ z, localGreen (y,z) * F z ∂domainMeasure D.carrier) -
          ∫ z, greenCutoffCorrection p γ a χ globalGreen localGreen transition z y * F z ∂domainMeasure D.carrier :=
        hpair.2.2.2
      _ = ∫ z, (localGreen (y,z) - greenCutoffCorrection p γ a χ globalGreen localGreen transition z y) * φ z
          ∂domainMeasure D.carrier := by
        simp only [sub_mul]
        exact (integral_sub hpair.2.1 hpair.2.2.1).symm
  have h := heq (show x ∈ O from ⟨hx,by simpa only [mem_singleton_iff] using hxy⟩)
  change globalGreen (y,x) = localGreen (y,x) - greenCutoffCorrection p γ a χ globalGreen localGreen transition x y at h
  rw [actualSingularGreenKernel_symmetric D hp hp2 γ a hγ haCont R hR hRreg haR y x,
    uniformGreenKernel_symmetric W hWb p c C δ N hp hc hC hδ hN γ a hγW haW hlo hhi halo hahi y x] at h
  exact h

include hB hU hQ hχone htrans hUW hQW hUQ in
 theorem actualSingularGreenKernel_difference_has_smooth_extension (hQB : Q ⊆ B) :
    ∃ H : Space (m+1) × Space (m+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) H (Q ×ˢ Q) ∧
      ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → globalGreen (x,y) - localGreen (x,y) = H (x,y) := by
  refine ⟨(fun z => -greenCutoffCorrection p γ a χ globalGreen localGreen transition z.1 z.2),
    (actualSingularGreenCorrection_joint_contDiffOn D hp hp2 γ a hγ haCont R hR hRreg haR
      W hWR c C δ N hc hC hδ hN hlo hhi halo hahi χ B U Q hB hU hQ htrans hUW hQW hUQ).neg,?_⟩
  intro x hx y hy hxy
  have h := actualSingularGreenKernel_eq_local_sub_correction D hp hp2 γ a hγ haCont R hR hRreg haR
    W hWR c C δ N hc hC hδ hN hlo hhi halo hahi χ B U Q hB hU hQ hχone htrans hUW hQW hUQ hQB x y hx hy hxy
  linarith

end WeightedCalderon.SingularSource
end
