import CT01ActualOutgoingPointIso
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingPointMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.Unknotting.KnotType
open GP031045V2 GP031047 GP031049 GP031050 GP031055 GP031058
open CT01CurrentOutgoingPhysicalProductCollar CT01CurrentOutgoingClosedMembership
open CT01CurrentLiteralSourceCircleHomeomorph CT01CurrentSurfaceCompactCoverPullback
open CT01OutgoingCutSignedClosure
attribute [local instance] quotientTopology
open CT01ActualRetainedClockAngleSquare CT01CurrentOutgoingPhysicalProductCollar
open CategoryTheory
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

open CT01ActualOutgoingOpenSquare CT01OriginalOutgoingPointedProduct
open DifferentialGeometry.Topology
open CategoryTheory
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "J" => (Ioo (0:ℝ) 1)

open CT01ActualOutgoingPointExcision CT01NativeSquareRadial
local notation "Q" => unitInterval × unitInterval

open CT01ActualOutgoingSquarePair
local notation "p0" => CT01NativeSquareRadial.center

open CT01ActualOutgoingPointIso
#check integralRelativeHomologyOpenPartialHomeomorphIso_local_restriction

private theorem relative_map_of_exact_open_chart {X Y' : Type}
    [TopologicalSpace X] [TopologicalSpace Y'] [T2Space X] [T2Space Y']
    (n : ℕ) (e : OpenPartialHomeomorph X Y') (L : Set Y') (hL : IsCompact L)
    (hL' : L ⊆ e.target) (f : C(X,Y')) (hagree : ∀ (p : e.source), e p.val = f p.val)
    (hf : MapsTo f (e.symm '' L)ᶜ Lᶜ) :
    Function.Bijective (integralRelativeHomologyMap n f hf) := by
  let A : Set X := (e.symm '' L)ᶜ
  have ht : e.symm '' L ⊆ e.source := by
    rintro _ ⟨p,hp,rfl⟩
    exact e.map_target (hL' hp)
  have hAo : IsOpen A := (hL.image_of_continuousOn (e.symm.continuousOn.mono hL')).isClosed.isOpen_compl
  have hcover : A ∪ e.source = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ e.symm '' L
    · exact Or.inr (ht hx)
    · exact Or.inl hx
  let E := integralRelativeOpenExcisionIso n A e.source hAo e.open_source hcover
  let D := integralRelativeHomologyOpenPartialHomeomorphIso n e L hL hL'
  let i : C(e.source,X) := singularSubspaceInclusion e.source
  let U := subspaceIntersection A e.source
  have hi : MapsTo i U A := fun _ h => h
  let g : C(e.source,Y') := ⟨fun p => e p.val,continuousOn_iff_continuous_domRestrict.mp e.continuousOn⟩
  have eg : g = f.comp i := ContinuousMap.ext hagree
  have hg : MapsTo g U Lᶜ := eg.symm ▸ (show MapsTo (f.comp i) U Lᶜ from hf.comp hi)
  have c : D.hom.hom ∘ₗ E.hom.hom = integralRelativeHomologyMap n g hg :=
    integralRelativeHomologyOpenPartialHomeomorphIso_comp_excision n e L hL hL'
  have Eread : E.hom.hom = integralRelativeHomologyMap n i hi :=
    integralRelativeOpenExcisionIso_hom n A e.source hAo e.open_source hcover
  have c' : D.hom.hom ∘ₗ E.hom.hom = (integralRelativeHomologyMap n f hf) ∘ₗ E.hom.hom := by
    rw [c, Eread]
    simpa only [eg] using (integralRelativeHomologyMap_comp n i f hi hf)
  have eq : D.hom.hom = integralRelativeHomologyMap n f hf := by
    ext a
    obtain ⟨b, rfl⟩ := E.toLinearEquiv.surjective a
    exact DFunLike.congr_fun c' b
  exact eq ▸ D.toLinearEquiv.bijective

/-- Actual map of the literal posted closed model square to the same outgoing
Σ puncture. The homeomorphism/excision proof is on its genuine open interior. -/
theorem original_same_outgoing_point_map_bijective
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    ∃ h : MapsTo (exactNativeSquarePosting x d G t η hη hlt) puncture
        (({sameOutgoingPoint x d G t η hη hlt}:Set Y)ᶜ),
      Function.Bijective (integralRelativeHomologyMap 2 (exactNativeSquarePosting x d G t η hη hlt) h) := by
  let _ : T2Space Y := GP031054.originalSigmaHausdorff x d G
  let e := sameNativeSquareOpenPartialHomeomorph x d G t η hη hlt
  let f := exactNativeSquarePosting x d G t η hη hlt
  let q := sameOutgoingPoint x d G t η hη hlt
  have he : e p0 = q := exact_native_square_posts_center x d G t η hη hlt
  have hp0 : p0 ∈ e.source := center_in_exact_real_square_interior
  have hq : ({q}:Set Y) ⊆ e.target :=
    singleton_subset_iff.mpr (Eq.mp (congrArg (fun p : Y => p ∈ e.target) he) (e.map_source hp0))
  have hpre : f ⁻¹' (({q}:Set Y)ᶜ) = puncture := exact_native_square_posts_puncture x d G t η hη hlt
  have hA : (e.symm '' ({q}:Set Y))ᶜ = puncture := actual_chart_inverse_puncture x d G t η hη hlt
  have h : MapsTo f puncture ({q}:Set Y)ᶜ := by
    intro p hp
    show p ∈ f ⁻¹' (({q}:Set Y)ᶜ)
    exact Eq.mpr (congrArg (fun S : Set Q => p ∈ S) hpre) hp
  have hf : MapsTo f (e.symm '' ({q}:Set Y))ᶜ ({q}:Set Y)ᶜ := hA.symm ▸ h
  have hb := relative_map_of_exact_open_chart 2 e ({q}:Set Y) isCompact_singleton hq f
    (fun p => actual_square_chart_same_posting x d G t η hη hlt p.val) hf
  have carry {A B : Set Q} (hA' : A=B)
      {u : MapsTo f A ({q}:Set Y)ᶜ} {v : MapsTo f B ({q}:Set Y)ᶜ} :
      Function.Bijective (integralRelativeHomologyMap 2 f u) →
        Function.Bijective (integralRelativeHomologyMap 2 f v) := by
    cases hA'
    exact id
  exact ⟨h,carry hA hb⟩

#print axioms original_same_outgoing_point_map_bijective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingPointMap
