import P043OriginalOutgoingCylinderTensor
import P043ModelDerivativeFixedComposition
import P053E29OriginalPhysicalCylinderOrbitTypes

/-! The literal outgoing cylinder finite action on its original regular
end. Its positive generator is the original GG24 boundary deck, and the
same physical end point and every derivative slot are fixed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingActiveDeck
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open Geometry.GG01 Geometry.GG22 Geometry.GG24 Geometry.GG25Canonical Geometry.GG41Original
open P037OriginalFlat P037OriginalProduct P037ActualNative P037ActualProductDeck
open P043OriginalOutgoingCylinderTensor
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (hn : 0<n)
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ Y := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "VT" => BoundaryCoord×ℝ
local notation "Deck" => outgoingCylinderFiniteDiffeomorph x d n hn

theorem boundary_value (k : ZMod n) (y : Y) :
    (outgoingBoundaryAction n x d hn k y).val.2=y.val.2 := by
  change (nativeFiniteDeck (outgoingBoundaryPositive x d n hn) k y).val.2=y.val.2
  rw [nativeFiniteDeck,nativeIterateHomeomorph_apply]
  exact GG39bActualDeck.outgoingPositive_iterate_base x d n hn k.val y

theorem maps_active (k : ZMod n) : MapsTo (Deck k) (active x d n) (active x d n) := by
  intro p hp
  rw [outgoingCylinder_action]
  refine ⟨?_,hp.2⟩
  change (outgoingBoundaryAction n x d hn k p.1).val.2∉Set.range d.representative
  rw [boundary_value]
  exact hp.1

def move (k : ZMod n) (p : active x d n) : active x d n :=
  ⟨Deck k p.val,maps_active x d n hn k p.property⟩

theorem move_value (k : ZMod n) (p : active x d n) :
    (move x d n hn k p).val=Deck k p.val := rfl

theorem move_smooth (k : ZMod n) : ContMDiff J J ∞ (move x d n hn k) := by
  apply (ContMDiff.subtypeVal_comp_iff (active x d n) _).mp
  exact (Deck k).contMDiff.comp contMDiff_subtype_val

theorem move_derivative (k : ZMod n) (p : active x d n) :
    (mfderiv J J (move x d n hn k) p : VT→L[ℝ]VT)=mfderiv J J (Deck k) p.val := by
  have he : (Subtype.val ∘ move x d n hn k) =ᶠ[𝓝 p]
      (Deck k ∘ (Subtype.val : active x d n→Y×ℝ)) :=
    Filter.Eventually.of_forall (move_value x d n hn k)
  have hd := he.mfderiv_eq (I:=J) (I':=J)
  rw [mfderiv_comp p
      ((contMDiff_subtype_val (I:=J) (n:=∞) (U:=active x d n)
        (move x d n hn k p)).mdifferentiableAt (by simp))
      ((move_smooth x d n hn k p).mdifferentiableAt (by simp)),
    mfderiv_comp p (((Deck k).contMDiff p.val).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I:=J) (n:=∞) (U:=active x d n) p).mdifferentiableAt (by simp)),
    GC01.openSubtype_mfderiv_identity,GC01.openSubtype_mfderiv_identity] at hd
  exact hd

variable (S : ASDSetup.Raw.{u} d.disk n x.omega)

theorem point_move (k : ZMod n) (p : active x d n) :
    point x d n S (move x d n hn k p)=point x d n S p := by
  rw [point_eq_source,point_eq_source]
  apply Subtype.ext
  change openEndMap (d:=d.disk) true
    (((Deck k p.val).1).val.2,⟨(Deck k p.val).2,(move x d n hn k p).property.2⟩)=
      openEndMap (d:=d.disk) true (p.val.1.val.2,⟨p.val.2,p.property.2⟩)
  apply congrArg (openEndMap (d:=d.disk) true)
  have hm : Deck k p.val=(outgoingBoundaryAction n x d hn k p.val.1,p.val.2) :=
    outgoingCylinder_action n x d hn k p.val
  apply Prod.ext
  · exact (congrArg (fun q : Y×ℝ=>q.1.val.2) hm).trans (boundary_value x d n hn k p.val.1)
  · apply Subtype.ext
    have ht := congrArg (fun q : Y×ℝ=>q.2) hm
    exact ht

set_option maxHeartbeats 20000 in
theorem point_model_derivative (k : ZMod n) (p : active x d n) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (P043ModelDerivative.modelDerivative J (𝓡 4) (point x d n S) (move x d n hn k p)).comp
        (mfderiv J J (Deck k) p.val : VT→L[ℝ]VT)=
      P043ModelDerivative.modelDerivative J (𝓡 4) (point x d n S) p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hT : P043ModelDerivative.modelDerivative J J (move x d n hn k) p=
      (mfderiv J J (Deck k) p.val : VT→L[ℝ]VT) :=
    (P043ModelDerivative.eq_mfderiv J J (move x d n hn k) p).trans
      (move_derivative x d n hn k p)
  exact P043ModelDerivative.of_contMDiff J (𝓡 4)
    (point x d n S) (move x d n hn k) p (mfderiv J J (Deck k) p.val)
    (point_smooth x d n S) (move_smooth x d n hn k) hT (point_move x d n hn S k)

set_option maxHeartbeats 30000 in
theorem point_derivative (k : ZMod n) (p : active x d n) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    P043ModelDerivative.modelComp (E:=VT) (F:=Model 4)
        (mfderiv J (𝓡 4) (point x d n S) (move x d n hn k p) : VT→L[ℝ]Model 4)
        (mfderiv J J (Deck k) p.val : VT→L[ℝ]VT)=
      (mfderiv J (𝓡 4) (point x d n S) p : VT→L[ℝ]Model 4) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact P043ModelDerivative.to_mfderiv_fixed J (𝓡 4) (point x d n S) (move x d n hn k) p
    (mfderiv J J (Deck k) p.val) (point_model_derivative x d n hn S k p)

theorem boundary_regular_deck :
    Semiconj (fun b : ActualBoundaryCover x d n=>(outgoingRegularBoundaryEquiv x d n b).val)
      (actualBoundaryPositiveDeck x d n) (outgoingBoundaryPositive x d n hn) := by
  intro b
  exact (actual_full_deck_regular x d n hn b).symm

theorem boundaryCover_move (k : ZMod n) (p : active x d n) :
    boundaryCover x d n (move x d n hn k p)=
      (actualBoundaryPositiveDeck x d n)^[k.val] (boundaryCover x d n p) := by
  apply (outgoingRegularBoundaryEquiv x d n).injective
  apply Subtype.ext
  have he := (boundary_regular_deck x d n hn).iterate_right k.val (boundaryCover x d n p)
  change (outgoingRegularBoundaryEquiv x d n
    ((outgoingRegularBoundaryEquiv x d n).symm
      (parameter x d n (move x d n hn k p)).1)).val=_
  rw [Equiv.apply_symm_apply]
  rw [he]
  change (Deck k p.val).1=
    (outgoingBoundaryPositive x d n hn)^[k.val]
      (outgoingRegularBoundaryEquiv x d n ((outgoingRegularBoundaryEquiv x d n).symm
        (parameter x d n p).1)).val
  rw [Equiv.apply_symm_apply,outgoingCylinder_action]
  change nativeFiniteDeck (outgoingBoundaryPositive x d n hn) k p.val.1=_
  rw [nativeFiniteDeck,nativeIterateHomeomorph_apply]
  rfl

theorem pulled_iterate_physical (j : ℕ) (e : ActualPulledEndCover x d S) :
    ((actualOutgoingPositiveDeck x d S.completion n)^[j] e).val.2=e.val.2 := by
  have he : Semiconj (fun e : ActualPulledEndCover x d S=>e.val.2)
      (actualOutgoingPositiveDeck x d S.completion n) id := fun _=>rfl
  simpa using he.iterate_right j e

theorem pulled_iterate_boundary (j : ℕ) (e : ActualPulledEndCover x d S) :
    ((actualOutgoingPositiveDeck x d S.completion n)^[j] e).val.1=
      (actualBoundaryPositiveDeck x d n)^[j] e.val.1 := by
  have he : Semiconj (fun e : ActualPulledEndCover x d S=>e.val.1)
      (actualOutgoingPositiveDeck x d S.completion n) (actualBoundaryPositiveDeck x d n) := fun _=>rfl
  exact he.iterate_right j e

theorem posting_move (k : ZMod n) (p : active x d n) :
    posting x d n S (move x d n hn k p)=
      (actualOutgoingPositiveDeck x d S.completion n)^[k.val] (posting x d n S p) := by
  apply Subtype.ext
  apply Prod.ext
  · rw [pulled_iterate_boundary]
    exact boundaryCover_move x d n hn k p
  · rw [pulled_iterate_physical]
    apply Subtype.ext
    exact point_move x d n hn S k p

#print axioms point_model_derivative
#print axioms point_derivative
#print axioms posting_move
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingActiveDeck
