import P012WholeOriginal
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG07
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG11
import P026MetricLie

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG28Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG26CanonicalFibre
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open scoped ContDiff
universe u

/-- A universe lift only. The norm, inner product, coefficients, and all
readbacks are literally those of the original retained adjoint model. -/
instance liftedNativeInner : InnerProductSpace ℝ (ULift.{u} AdjointModel) where
  toNormedSpace := inferInstance
  inner a b := inner ℝ a.down b.down
  norm_sq_eq_re_inner a := InnerProductSpace.norm_sq_eq_re_inner a.down
  conj_inner_symm a b := InnerProductSpace.conj_inner_symm a.down b.down
  add_left a b c := InnerProductSpace.add_left a.down b.down c.down
  smul_left a b r := InnerProductSpace.smul_left a.down b.down r

section Transport
variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (e : F ≃ₗᵢ[ℝ] AdjointModel)

def pullNativeBracket : F →L[ℝ] F →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ F AdjointModel F
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (nativeBracket.bilinearComp e.toContinuousLinearEquiv.toContinuousLinearMap
      e.toContinuousLinearEquiv.toContinuousLinearMap)

theorem pullNativeBracket_apply (a b : F) :
    pullNativeBracket e a b = e.symm (nativeBracket (e a) (e b)) := rfl

theorem pullNativeBracket_read (a b : F) :
    e (pullNativeBracket e a b) = nativeBracket (e a) (e b) :=
  e.apply_symm_apply _

theorem pullNativeBracket_skew (a b : F) :
    pullNativeBracket e a b = -pullNativeBracket e b a := by
  apply e.injective
  rw [map_neg, pullNativeBracket_read, pullNativeBracket_read, nativeBracket_skew]

theorem pullNativeBracket_jacobi (a b c : F) :
    pullNativeBracket e a (pullNativeBracket e b c) +
    pullNativeBracket e b (pullNativeBracket e c a) +
    pullNativeBracket e c (pullNativeBracket e a b) = 0 := by
  apply e.injective
  simp only [map_add, map_zero, pullNativeBracket_read]
  exact nativeBracket_jacobi _ _ _

def pullNativeOrientation : ContinuousAlternatingMap ℝ F ℝ (Fin 3) :=
  nativeOrientation.compContinuousLinearMap e.toContinuousLinearEquiv.toContinuousLinearMap

theorem pullNativeOrientation_metric (v : Fin 3 → F) :
    pullNativeOrientation e v = (1/2 : ℝ) * inner ℝ (pullNativeBracket e (v 0) (v 1)) (v 2) := by
  change nativeOrientation (fun j => e (v j)) = _
  rw [nativeOrientation_metric_bracket, ← pullNativeBracket_read, e.inner_map_map]

theorem pullNativeOrientation_nonzero : pullNativeOrientation e ≠ 0 := by
  intro h
  apply nativeOrientation_nonzero
  apply ContinuousAlternatingMap.ext
  intro v
  have hv := congrArg (fun f : ContinuousAlternatingMap ℝ F ℝ (Fin 3) =>
    f (fun j => e.symm (v j))) h
  change nativeOrientation (fun j => e (e.symm (v j))) = 0 at hv
  change nativeOrientation v = 0
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hv

theorem pullNativeOrientation_preserved
    (g : F ≃ₗᵢ[ℝ] F)
    (hg : ∀ a b, g (pullNativeBracket e a b) = pullNativeBracket e (g a) (g b))
    (v : Fin 3 → F) :
    pullNativeOrientation e (fun j => g (v j)) = pullNativeOrientation e v := by
  rw [pullNativeOrientation_metric, pullNativeOrientation_metric, ← hg, g.inner_map_map]
end Transport

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle)

/-- All inherited chart kinds, with the exact one initial cap fibre and the
original retained native adjoint fibre (universe-lifted, with explicit readback). -/
def originalChartFibre : Normalized809Index x d n S → Type u
  | .inl _ => V S hS hAb anchor
  | .inr (.inl _) => V S hS hAb anchor
  | .inr (.inr _) => ULift.{u} AdjointModel

instance originalChartNormed (i : Normalized809Index x d n S) :
    NormedAddCommGroup (originalChartFibre x d n S hS hAb anchor i) := by
  rcases i with q|q|q|q <;> dsimp [originalChartFibre] <;> infer_instance

instance originalChartInner (i : Normalized809Index x d n S) :
    InnerProductSpace ℝ (originalChartFibre x d n S hS hAb anchor i) := by
  rcases i with q|q|q|q <;> dsimp [originalChartFibre] <;> infer_instance

def originalChartCoordinates (i : Normalized809Index x d n S) :
    originalChartFibre x d n S hS hAb anchor i ≃ₗᵢ[ℝ] AdjointModel := by
  rcases i with q|q|q|q
  · exact (initialFrame S hS hAb anchor).symm
  · exact (initialFrame S hS hAb anchor).symm
  · exact LinearIsometryEquiv.ulift ℝ AdjointModel
  · exact LinearIsometryEquiv.ulift ℝ AdjointModel

instance originalChartFinite (i : Normalized809Index x d n S) :
    FiniteDimensional ℝ (originalChartFibre x d n S hS hAb anchor i) :=
  FiniteDimensional.of_injective (originalChartCoordinates x d n S hS hAb anchor i).toLinearMap
    (originalChartCoordinates x d n S hS hAb anchor i).injective

theorem originalChart_rank_three (i : Normalized809Index x d n S) :
    Module.finrank ℝ (originalChartFibre x d n S hS hAb anchor i) = 3 := by
  rw [(originalChartCoordinates x d n S hS hAb anchor i).toLinearEquiv.finrank_eq]
  exact native_rank_three

def originalChartBracket (i : Normalized809Index x d n S) :=
  pullNativeBracket (originalChartCoordinates x d n S hS hAb anchor i)

def originalChartOrientation (i : Normalized809Index x d n S) :=
  pullNativeOrientation (originalChartCoordinates x d n S hS hAb anchor i)

theorem originalChart_bracket_read
    (i : Normalized809Index x d n S)
    (a b : originalChartFibre x d n S hS hAb anchor i) :
    originalChartCoordinates x d n S hS hAb anchor i
      (originalChartBracket x d n S hS hAb anchor i a b) =
    nativeBracket (originalChartCoordinates x d n S hS hAb anchor i a)
      (originalChartCoordinates x d n S hS hAb anchor i b) :=
  pullNativeBracket_read _ _ _

theorem originalChart_cap_bracket
    (q : Geometry.GG02.Outgoing809.actual962FullPiece x d n)
    (a b : V S hS hAb anchor) :
    originalChartBracket x d n S hS hAb anchor (.inl q) a b = originalFibreBracket a b := by
  apply (initialFrame S hS hAb anchor).symm.injective
  change (initialFrame S hS hAb anchor).symm
    (pullNativeBracket (initialFrame S hS hAb anchor).symm a b) = _
  rw [pullNativeBracket_read, nativeBracket_original, initialFrame_inverse_bracket]


local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- Original finite deck representation, before the canonical universe lift. -/
def originalChartNativeDeck (hn : 0 < n) (β : ℝ) (i : Normalized809Index x d n S) :
    ZMod (normalized809Family x d n S hn β i).order → AdjointModel ≃ₗᵢ[ℝ] AdjointModel := by
  rcases i with q|q|q|q
  · rcases q with ⟨q|q,hq⟩
    · exact fun _ => LinearIsometryEquiv.refl ℝ AdjointModel
    · exact fun k => Geometry.GG26.originalFiniteIsometry S.bundle
        (S.atlas.charts (Geometry.GG21PositiveAxisPoint.positiveAxisSurface (d:=d.disk) anchor)) k
  · exact fun k => Geometry.GG26.originalFiniteIsometry S.bundle
      (S.atlas.charts (Geometry.GG21PositiveAxisPoint.positiveAxisSurface (d:=d.disk) anchor)) k
  · exact fun k => Geometry.GG26.originalFiniteIsometry S.bundle (S.atlas.charts q.1) k
  · exact fun _ => LinearIsometryEquiv.refl ℝ AdjointModel

theorem originalChartNativeDeck_zero (hn : 0 < n) (β : ℝ)
    (i : Normalized809Index x d n S) (a : AdjointModel) :
    originalChartNativeDeck x d n S anchor hn β i 0 a = a := by
  rcases i with q|q|q|q
  · rcases q with ⟨q|q,hq⟩
    · rfl
    · exact congrArg (fun e : AdjointModel ≃ₗᵢ[ℝ] AdjointModel => e a)
        (Geometry.GG26.originalFiniteIsometry_zero _ _)
  · exact congrArg (fun e : AdjointModel ≃ₗᵢ[ℝ] AdjointModel => e a)
        (Geometry.GG26.originalFiniteIsometry_zero _ _)
  · exact congrArg (fun e : AdjointModel ≃ₗᵢ[ℝ] AdjointModel => e a)
        (Geometry.GG26.originalFiniteIsometry_zero _ _)
  · rfl

theorem originalChartNativeDeck_add (hn : 0 < n) (β : ℝ)
    (i : Normalized809Index x d n S)
    (g h : ZMod (normalized809Family x d n S hn β i).order) (a : AdjointModel) :
    originalChartNativeDeck x d n S anchor hn β i (g+h) a =
      originalChartNativeDeck x d n S anchor hn β i g
        (originalChartNativeDeck x d n S anchor hn β i h a) := by
  rcases i with q|q|q|q
  · rcases q with ⟨q|q,hq⟩
    · rfl
    · exact Geometry.GG26.originalFiniteIsometry_add _ _ g h a
  · exact Geometry.GG26.originalFiniteIsometry_add _ _ g h a
  · exact Geometry.GG26.originalFiniteIsometry_add _ _ g h a
  · rfl

theorem originalChartNativeDeck_bracket (hn : 0 < n) (β : ℝ)
    (i : Normalized809Index x d n S)
    (g : ZMod (normalized809Family x d n S hn β i).order) (a b : AdjointModel) :
    originalChartNativeDeck x d n S anchor hn β i g (nativeBracket a b) =
      nativeBracket (originalChartNativeDeck x d n S anchor hn β i g a)
        (originalChartNativeDeck x d n S anchor hn β i g b) := by
  rcases i with q|q|q|q
  · rcases q with ⟨q|q,hq⟩
    · rfl
    · exact Geometry.GG26.originalFiniteIsometry_bracket _ _ g a b
  · exact Geometry.GG26.originalFiniteIsometry_bracket _ _ g a b
  · exact Geometry.GG26.originalFiniteIsometry_bracket _ _ g a b
  · rfl

def originalChartDeck (hn : 0 < n) (β : ℝ) (i : Normalized809Index x d n S)
    (g : ZMod (normalized809Family x d n S hn β i).order) :
    originalChartFibre x d n S hS hAb anchor i ≃ₗᵢ[ℝ] originalChartFibre x d n S hS hAb anchor i :=
  ((originalChartCoordinates x d n S hS hAb anchor i).trans
    (originalChartNativeDeck x d n S anchor hn β i g)).trans
      (originalChartCoordinates x d n S hS hAb anchor i).symm

theorem originalChartDeck_read (hn : 0 < n) (β : ℝ) (i : Normalized809Index x d n S)
    (g : ZMod (normalized809Family x d n S hn β i).order)
    (a : originalChartFibre x d n S hS hAb anchor i) :
    originalChartCoordinates x d n S hS hAb anchor i
      (originalChartDeck x d n S hS hAb anchor hn β i g a) =
    originalChartNativeDeck x d n S anchor hn β i g
      (originalChartCoordinates x d n S hS hAb anchor i a) := by
  simp only [originalChartDeck, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]

theorem originalChartDeck_zero (hn : 0 < n) (β : ℝ) (i : Normalized809Index x d n S)
    (a : originalChartFibre x d n S hS hAb anchor i) :
    originalChartDeck x d n S hS hAb anchor hn β i 0 a = a := by
  apply (originalChartCoordinates x d n S hS hAb anchor i).injective
  rw [originalChartDeck_read, originalChartNativeDeck_zero]

theorem originalChartDeck_add (hn : 0 < n) (β : ℝ) (i : Normalized809Index x d n S)
    (g h : ZMod (normalized809Family x d n S hn β i).order)
    (a : originalChartFibre x d n S hS hAb anchor i) :
    originalChartDeck x d n S hS hAb anchor hn β i (g+h) a =
    originalChartDeck x d n S hS hAb anchor hn β i g
      (originalChartDeck x d n S hS hAb anchor hn β i h a) := by
  apply (originalChartCoordinates x d n S hS hAb anchor i).injective
  rw [originalChartDeck_read, originalChartDeck_read, originalChartDeck_read,
    originalChartNativeDeck_add]

theorem originalChartDeck_bracket (hn : 0 < n) (β : ℝ) (i : Normalized809Index x d n S)
    (g : ZMod (normalized809Family x d n S hn β i).order)
    (a b : originalChartFibre x d n S hS hAb anchor i) :
    originalChartDeck x d n S hS hAb anchor hn β i g
      (originalChartBracket x d n S hS hAb anchor i a b) =
    originalChartBracket x d n S hS hAb anchor i
      (originalChartDeck x d n S hS hAb anchor hn β i g a)
      (originalChartDeck x d n S hS hAb anchor hn β i g b) := by
  apply (originalChartCoordinates x d n S hS hAb anchor i).injective
  simp only [originalChartDeck_read, originalChartBracket, pullNativeBracket_read]
  exact originalChartNativeDeck_bracket x d n S anchor hn β i g _ _

theorem originalChartDeck_orientation (hn : 0 < n) (β : ℝ) (i : Normalized809Index x d n S)
    (g : ZMod (normalized809Family x d n S hn β i).order)
    (v : Fin 3 → originalChartFibre x d n S hS hAb anchor i) :
    originalChartOrientation x d n S hS hAb anchor i
      (fun j => originalChartDeck x d n S hS hAb anchor hn β i g (v j)) =
    originalChartOrientation x d n S hS hAb anchor i v :=
  pullNativeOrientation_preserved _ _ (originalChartDeck_bracket x d n S hS hAb anchor hn β i g) v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG28Construction

