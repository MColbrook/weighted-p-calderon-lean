module

public import SingularGreenDiagonalComparison
public import WindowParametrixGeometry
public import OffDiagonalSmoothExtension

/-! Full prescribed-window smooth comparison in the singular branch.
The local diagonal germs are constructed using cutoffs inside THE SAME
prescribed local inverse domain. Genuine AE gluing supplies one jointly
smooth extension on its whole product, rather than only on a neighborhood
of one diagonal point. The raw endpoint quantifies over every open window
whose closure lies in the actual regular set, deriving all numerical bands.
In particular it preserves the source's every-sufficiently-small-regular-ball
quantifier. No local inverse, cutoff, band or smoothing witness is an input.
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
local notation "globalGreen" => actualSingularGreenKernel D hp hp2 γ a hγ haCont R hR hRreg haR

section FixedWindow
variable (W : TopologicalSpace.Opens (Space (m+1))) (hWR : (W : Set (Space (m+1))) ⊆ R)
    (c C δ N : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (hlo : ∀ x ∈ W, c ≤ γ x) (hhi : ∀ x ∈ W, γ x ≤ C)
    (halo : ∀ x ∈ W, δ ≤ ‖a x‖) (hahi : ∀ x ∈ W, ‖a x‖ ≤ N)
local notation "hWΩ" => hWR.trans (hRreg.trans inter_subset_left)
local notation "hWb" => D.bounded.subset hWΩ
local notation "hγW" => smoothPositiveWeight_contDiffOn_regular D γ hγ W hWΩ
local notation "haW" => haR.mono hWR
local notation "localGreen" => uniformGreenKernel (m := m) W hWb p c C δ N hp hc hC hδ hN γ a hγW haW hlo hhi halo hahi

 theorem actualSingularGreenKernel_comparison_on_full_window :
    ∃ H : Space (m+1) × Space (m+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) H ((W : Set (Space (m+1))) ×ˢ W) ∧
      ∀ x ∈ W, ∀ y ∈ W, x ≠ y → globalGreen (x,y) - localGreen (x,y) = H (x,y) := by
  have hglob : ContDiffOn ℝ (⊤ : ℕ∞) globalGreen
      (SuperquadraticSource.regularOffDiagonal (W : Set (Space (m+1)))) :=
    (actualSingularGreenKernel_smooth D hp hp2 γ a hγ haCont R hR hRreg haR).mono
      (fun z hz => ⟨hWR hz.1,hWR hz.2.1,hz.2.2⟩)
  have hlocal := uniformGreenKernel_smooth W hWb p c C δ N hp hc hC hδ hN γ a hγW haW hlo hhi halo hahi
  apply exists_global_smooth_extension_off_diagonal (W : Set (Space (m+1))) W.isOpen
    (fun z => globalGreen z - localGreen z) (hglob.sub hlocal)
  intro q hq
  obtain ⟨χ,B,U,Q,hB,hU,hQ,hqQ,hχone,hQB,hQW,hUW,hUQ,htrans,hQc,hQclosBW⟩ :=
    exists_parametrix_geometry_in_window W q hq
  obtain ⟨H,hH,hEq⟩ := actualSingularGreenKernel_difference_has_smooth_extension D hp hp2 γ a hγ haCont R hR hRreg haR
    W hWR c C δ N hc hC hδ hN hlo hhi halo hahi χ B U Q hB hU hQ hχone htrans hUW hQW hUQ hQB
  exact ⟨Q,hQ,hqQ,hQW,H,hH,hEq⟩

end FixedWindow

 theorem actualSingularGreenKernel_comparison_on_every_regular_window
    (W : TopologicalSpace.Opens (Space (m+1))) (hWclos : closure (W : Set (Space (m+1))) ⊆ R) :
    ∃ (c C δ N : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
        (hlo : ∀ x ∈ W, c ≤ γ x) (hhi : ∀ x ∈ W, γ x ≤ C)
        (halo : ∀ x ∈ W, δ ≤ ‖a x‖) (hahi : ∀ x ∈ W, ‖a x‖ ≤ N),
      ∃ H : Space (m+1) × Space (m+1) → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) H ((W : Set (Space (m+1))) ×ˢ W) ∧
        ∀ x ∈ W, ∀ y ∈ W, x ≠ y → globalGreen (x,y) -
          uniformGreenKernel (m := m) W
            (D.bounded.subset ((subset_closure.trans hWclos).trans (hRreg.trans inter_subset_left)))
            p c C δ N hp hc hC hδ hN γ a
            (smoothPositiveWeight_contDiffOn_regular D γ hγ W
              ((subset_closure.trans hWclos).trans (hRreg.trans inter_subset_left)))
            (haR.mono (subset_closure.trans hWclos)) hlo hhi halo hahi (x,y) = H (x,y) := by
  have hWR : (W : Set (Space (m+1))) ⊆ R := subset_closure.trans hWclos
  have hWΩ := hWR.trans (hRreg.trans inter_subset_left)
  have hWb : Bornology.IsBounded (W : Set (Space (m+1))) := D.bounded.subset hWΩ
  obtain ⟨δ,hδ,hband⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ W, δ ≤ ‖a x‖ := by
    by_cases hne : (W : Set (Space (m+1))).Nonempty
    · obtain ⟨z,hz,hmin⟩ := hWb.isCompact_closure.exists_isMinOn (hne.mono subset_closure)
        ((haR.continuousOn).mono hWclos).norm
      exact ⟨‖a z‖,norm_pos_iff.mpr (hRreg (hWclos hz)).2,fun x hx => hmin (subset_closure hx)⟩
    · exact ⟨1,zero_lt_one,fun x hx => False.elim (hne ⟨x,hx⟩)⟩
  obtain ⟨c,C,N,hc,hC,hN,hγW,hlo,hhi,hahi⟩ := singular_regular_background_bounds D γ a hγ haCont W hWΩ
  obtain ⟨H,hH,hEq⟩ := actualSingularGreenKernel_comparison_on_full_window D hp hp2 γ a hγ haCont R hR hRreg haR
    W hWR c C δ N hc hC hδ hN hlo hhi hband hahi
  exact ⟨c,C,δ,N,hc,hC,hδ,hN,hlo,hhi,hband,hahi,H,hH,hEq⟩

end WeightedCalderon.SingularSource
end
