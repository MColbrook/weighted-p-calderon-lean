module
public import ActualNormalStripEnlargement
public import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic

/-! The genuine outer frontier of the half-width physical enlargement is
EXACTLY the negative-time normal face. Compactness excludes other frontier
points and endpoint injectivity excludes interior-strip representations of the
outer face. No frontier identification is supplied as a hypothesis.
New Codex AI; checked collar and Mathlib topology reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem normal_strip_enlargement_frontier
    {Q Y : Type*} [TopologicalSpace Q] [CompactSpace Q] [MetricSpace Y]
    (E : Q × ℝ → Y) (δ : ℝ) (hδ : 0<δ)
    (hV : IsOpen (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (H : ((univ : Set Q) ×ˢ Ioo (-δ) δ) ≃ₜ
      (E '' ((univ : Set Q) ×ˢ Ioo (-δ) δ)))
    (hH : ∀ q,(H q : Y)=E (q : Q × ℝ))
    (Ω : Set Y) (hΩ : IsOpen Ω) (hbΩ : Bornology.IsBounded Ω)
    (hZero : range (fun q : Q => E (q,0)) = frontier Ω)
    (hSide : ∀ q∈((univ : Set Q) ×ˢ Ioo (-δ) δ),(E q∈Ω ↔ 0<q.2)) :
    frontier (Ω ∪ E '' ((univ : Set Q) ×ˢ Ioo (-δ/2) (δ/2))) =
      range (fun q : Q => E (q,-δ/2)) := by
  let V : Set (Q × ℝ) := univ ×ˢ Ioo (-δ) δ
  let J : Set (Q × ℝ) := univ ×ˢ Ioo (-δ/2) (δ/2)
  let C : Set (Q × ℝ) := univ ×ˢ Icc (-δ/2) (δ/2)
  let A : Set Y := Ω ∪ E '' J
  obtain ⟨hOpen,_hBound,hClosure,_hAU,hK,_hKU,_hExterior,_hNeg⟩ :=
    normal_strip_enlargement_properties E δ hδ hV H hH Ω univ hΩ hbΩ
      hZero hSide (subset_univ _)
  have hJV : J⊆V := by
    intro q hq
    refine ⟨mem_univ _,?_,?_⟩ <;> linarith [hq.2.1,hq.2.2]
  have hCV : C⊆V := by
    intro q hq
    refine ⟨mem_univ _,?_,?_⟩ <;> linarith [hq.2.1,hq.2.2]
  have hJC : J⊆C := by
    intro q hq
    exact ⟨mem_univ _,hq.2.1.le,hq.2.2.le⟩
  have hClA : closure A⊆closure Ω∪E '' C := by
    apply closure_minimal
    · intro y hy
      rcases hy with hy|hy
      · exact Or.inl (subset_closure hy)
      · exact Or.inr (image_mono hJC hy)
    · exact isClosed_closure.union hK.isClosed
  have hFrontier : frontier A = closure A∩Aᶜ := by
    rw [frontier_eq_closure_inter_closure,hOpen.isClosed_compl.closure_eq]
  have hInj : InjOn E V := normal_time_image_injective E δ H hH
  have hf : Continuous (fun q : V => E (q : Q × ℝ)) := by
    have hEq : (fun q : V => E (q : Q × ℝ)) = fun q : V => (H q : Y) :=
      funext fun q => (hH q).symm
    rw [hEq]
    exact continuous_subtype_val.comp H.continuous
  have hE : ContinuousOn E V :=
    continuousOn_iff_continuous_restrict.mpr hf
  change frontier A = _
  ext y
  constructor
  · intro hy
    rw [hFrontier] at hy
    have hyC : y∈E '' C := (hClA hy.1).resolve_left
      (fun hyΩ => hy.2 (hClosure hyΩ))
    obtain ⟨⟨q,t⟩,hqt,rfl⟩ := hyC
    have hnotpos : ¬0<t := by
      intro ht
      exact hy.2 (Or.inl ((hSide (q,t) (hCV hqt)).mpr ht))
    have htlow : t≤-δ/2 := by
      apply le_of_not_gt
      intro hlt
      have htup : t<δ/2 := lt_of_le_of_lt (le_of_not_gt hnotpos) (half_pos hδ)
      exact hy.2 (Or.inr ⟨(q,t),⟨mem_univ _,hlt,htup⟩,rfl⟩)
    have htEq : t=-δ/2 := le_antisymm htlow hqt.2.1
    exact ⟨q,by rw [htEq]⟩
  · rintro ⟨q,rfl⟩
    have hqV : (q,-δ/2)∈V := ⟨mem_univ _,by constructor <;> linarith⟩
    have hNot : E (q,-δ/2)∉A := by
      intro hA
      rcases hA with hA|⟨z,hz,hzE⟩
      · have ht := (hSide (q,-δ/2) hqV).mp hA
        change 0< -δ/2 at ht
        linarith
      · have hzEq := hInj (hJV hz) hqV hzE
        have hztime := congrArg Prod.snd hzEq
        have hlt : -δ/2<z.2 := hz.2.1
        exact (ne_of_gt hlt) hztime
    have hPair : Continuous (fun t : ℝ => (q,t)) := by fun_prop
    have hAt : ContinuousAt (fun t : ℝ => E (q,t)) (-δ/2) :=
      (hE.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hqV)).comp
        hPair.continuousAt
    have htCl : -δ/2∈closure (Ioo (-δ/2) (δ/2)) := by
      rw [closure_Ioo (ne_of_lt (by linarith : -δ/2<δ/2))]
      exact ⟨le_rfl,by linarith⟩
    have hCl : E (q,-δ/2)∈closure A := by
      apply closure_mono _ (mem_closure_image hAt htCl)
      rintro z ⟨t,ht,rfl⟩
      exact Or.inr ⟨(q,t),⟨mem_univ _,ht⟩,rfl⟩
    rw [hFrontier]
    exact ⟨hCl,hNot⟩

end WeightedCalderon.GreenSource
