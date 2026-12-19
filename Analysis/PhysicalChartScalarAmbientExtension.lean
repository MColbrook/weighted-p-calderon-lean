module
public import LocalEuclideanHalfspaceAmbientExtension
public import BoundaryFaceRetraction
public import SourceExtension
import Mathlib.Tactic
/-! ONE genuine ambient C-infinity scalar extension through an actual physical
boundary chart. Only actual within-closure smoothness on the physical chart
source is assumed. True side/frontier geometry proves BOTH coordinate-closure
maps. The local closed-halfspace construction and an actual compact physical
cutoff construct the extension near the ENTIRE prescribed compact subset.
Reuses attributed OpenAICalderon smooth jets, actual chart geometry by earlier
Codex AI, project cutoffs and Mathlib calculus.
New assembly Codex AI. No original nonlinear PDE regularity is asserted. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set WeightedCalderon.ConductivityMetric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_physical_chart_compact_smooth_scalar_extension
    {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (m+1))))
    (e : OpenPartialHomeomorph
      (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (hSide : ∀ x∈e.source,x∈Ω↔0<e x (Fin.last m))
    (K : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hK : IsCompact K) (hKsource : K⊆e.source)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : ContDiffOn ℝ ∞ f (closure Ω∩e.source)) :
    ∃ V : Set (EuclideanSpace ℝ (Fin (m+1))),
      IsOpen V ∧ K⊆V ∧ V⊆e.source ∧
      ∃ F : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
        ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F⊆e.source ∧
        EqOn F f (V∩closure Ω) := by
  letI : NeZero (m+1) := ⟨Nat.succ_ne_zero m⟩
  have hBack : MapsTo e.symm ({y | 0≤y (Fin.last m)}∩e.target)
      (closure Ω∩e.source) := by
    intro y hy
    refine ⟨?_,e.map_target hy.2⟩
    by_cases hPos : 0<y (Fin.last m)
    · exact subset_closure (inverse_chart_positive_mapsTo Ω e (Fin.last m) hSide
        ⟨hy.2,hPos⟩)
    · have hz : y (Fin.last m)=0 := le_antisymm (le_of_not_gt hPos) hy.1
      exact frontier_subset_closure
        (inverse_chart_face_mem_frontier Ω e (Fin.last m) hSide y ⟨hy.2,hz⟩)
  have hfChart : ContDiffOn ℝ ∞ (f∘e.symm) ({y | 0≤y (Fin.last m)}∩e.target) :=
    hf.comp hei.contDiffOn hBack
  have hKchart : IsCompact (e '' K) := hK.image he.continuous
  have hKtarget : e '' K⊆e.target := by
    rintro y ⟨x,hx,rfl⟩
    exact e.map_source (hKsource hx)
  obtain ⟨Vc,hVc,hKVc,hVcTarget,Fc,hFc,_hFcc,_hFcSupport,hEqc⟩ :=
    exists_compact_smooth_extension_near_local_closed_coordinate_halfspace
      (e '' K) e.target hKchart e.open_target hKtarget (f∘e.symm) hfChart
  let W0 := e.source∩e ⁻¹' Vc
  have hW0 : IsOpen W0 := e.open_source.inter (hVc.preimage he.continuous)
  have hKW0 : K⊆W0 := fun x hx => ⟨hKsource hx,hKVc ⟨x,hx,rfl⟩⟩
  obtain ⟨χ,V,hχ,hχc,hχW0,hV,hKV,hVW0,hχone,_hχrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact K W0 hK hW0 hKW0
  have hForward (x : EuclideanSpace ℝ (Fin (m+1)))
      (hx : x∈closure Ω) (hxS : x∈e.source) : 0≤e x (Fin.last m) := by
    by_cases hxΩ : x∈Ω
    · exact ((hSide x hxS).mp hxΩ).le
    · have hxF : x∈frontier Ω := by
        rw [frontier]
        exact ⟨hx,fun hi => hxΩ (interior_subset hi)⟩
      exact (chart_coordinate_zero_at_frontier Ω e he (Fin.last m) hSide x hxS hxF).ge
  refine ⟨V,hV,hKV,hVW0.trans inter_subset_left,
    (fun x => χ x*Fc (e x)),hχ.mul (hFc.comp he),hχc.mul_right,
    tsupport_mul_subset_left.trans (hχW0.trans inter_subset_left),?_⟩
  intro x hx
  have hxW0 := hVW0 hx.1
  have hEq := hEqc ⟨hxW0.2,hForward x hx.2 hxW0.1⟩
  change χ x*Fc (e x)=f x
  calc
    _ = Fc (e x) := by rw [hχone hx.1,one_mul]
    _ = f (e.symm (e x)) := hEq
    _ = f x := congrArg f (e.left_inv hxW0.1)

end WeightedCalderon.InterfaceGluing
