module
public import FullHolderClosedDomainC1Reading
/-! Full closed C2alpha jets from the conventional assumptions: only
continuous value / first readings and a Holder second jet are required.
The actual lower Holder estimates are derived from compact C1 scalar
extensions. No lower Holder regularity certificate is an input. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000

theorem exists_actual_fullHolder2_of_continuous_top_jet
    {n : ℕ} [Fact (0 < n)] {U : Set (EuclideanSpace ℝ (Fin n))}
    [hU : SobolevSpace.Boundary.C1ExtensionAtlas n U]
    (r : EuclideanSpace ℝ (Fin n) → closure U)
    (hR : ∀ x∈U,Subtype.val (r x)=x)
    (a : ℝ) (ha0 : 0≤a) (ha1 : a≤1)
    (f : C(closure U,ℝ)) (g : Fin n → C(closure U,ℝ))
    (H : Fin n → Fin n → HolderScalar (closure U) a)
    (hfg : ∀ x∈U,HasFDerivAt (fun y => f (r y))
      (∑ i : Fin n,g i (r x) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x)
    (hgH : ∀ i : Fin n,∀ x∈U,HasFDerivAt (fun y => g i (r y))
      (∑ j : Fin n,holderScalarValue (closure U) (H i j) (r x) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x) :
    ∃ F : FullHolder2 (closure U) n r U hU.isOpen a,
      (∀ x : closure U,holderScalarValue (closure U) F.val.1 x=f x) ∧
      (∀ (i : Fin n) (x : closure U),
        holderScalarValue (closure U) (F.val.2.1 i) x=g i x) ∧ F.val.2.2=H := by
  classical
  obtain ⟨fExt,hfExt,hfExtc,hfExtRead,hfExtD⟩ :=
    exists_actual_C1_extension_of_closed_coordinate_jet r hR f g hfg
  obtain ⟨fH,hfH⟩ := exists_holderScalar_of_compact_C1 (closure U) a ha0 ha1
    fExt hfExt hfExtc
  have hfRead (x : closure U) : holderScalarValue (closure U) fH x=f x :=
    (hfH x).trans (hfExtRead x)
  have hgScalar (i : Fin n) :
      ∃ gH : HolderScalar (closure U) a,
        ∀ x : closure U,holderScalarValue (closure U) gH x=g i x := by
    let row : Fin n → C(closure U,ℝ) := fun j =>
      ⟨holderScalarValue (closure U) (H i j),(H i j).val.1.continuous⟩
    obtain ⟨Q,hQ,hQc,hQRead,hQD⟩ :=
      exists_actual_C1_extension_of_closed_coordinate_jet r hR (g i) row (hgH i)
    obtain ⟨q,hq⟩ := exists_holderScalar_of_compact_C1 (closure U) a ha0 ha1 Q hQ hQc
    exact ⟨q,fun x => (hq x).trans (hQRead x)⟩
  choose gH hgHRead using hgScalar
  have hfgH : ∀ x∈U,HasFDerivAt (fun y => holderScalarValue (closure U) fH (r y))
      (∑ i : Fin n,holderScalarValue (closure U) (gH i) (r x) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
    intro x hx
    simpa only [hfRead,hgHRead] using hfg x hx
  have hgHH : ∀ i : Fin n,∀ x∈U,
      HasFDerivAt (fun y => holderScalarValue (closure U) (gH i) (r y))
      (∑ j : Fin n,holderScalarValue (closure U) (H i j) (r x) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
    intro i x hx
    simpa only [hgHRead] using hgH i x hx
  exact ⟨fullHolder2OfReadings (closure U) n r U hU.isOpen a fH gH H hfgH hgHH,
    hfRead,hgHRead,rfl⟩

end WeightedCalderon.HolderBanach
end
