import P030GG38MeridianConnection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030GG38
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
  NativeWeakCurvatureConstruction NativeAdjointModelIdentification NativeSharpCommutatorBound
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport Geometry.GG16 Geometry.GG17
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG13Physical P026OriginalContext GG28Construction P026Connection
open P030GG38RetainedReturn

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance gg38RootTopologicalSpace : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance gg38RootMeasurableSpace : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance gg38RootBorelSpace : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "E" => selectedCoordinates x d n S hS hAb anchor hn Q.D7
local notation "A" => actualLowerCoordinates x d n S hS hAb anchor hn Q

theorem actual_raw_Cartan (i : Q.D7.native.Chart) :
    A i ((E i).symm originalNativeH) = diagonal 1 := by
  simp [actualLowerCoordinates_apply, actualLowerCoordinates, originalNativeH,
    nativeHilbertIsometry, colourFlipIsometry, colourFlip, rootFlip, SU2HilbertTrace.diagonal]

theorem actual_raw_lower (i : Q.D7.native.Chart) (c : ℂ) :
    A i ((E i).symm (originalNativeLowerRoot c)) = root c := by
  change colourFlip (nativeHilbertEquiv (E i ((E i).symm (originalNativeLowerRoot c)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  simp [originalNativeLowerRoot, lowerRoot, colourFlip, rootFlip, root]

/-- The same original Cartan is fixed by the real change. Consequently
the original negative angular residue retains its literal sign. -/
theorem actual_minus_residue (i : Q.D7.native.Chart) (Abar : F i) (etaForm : ℝ) :
    A i (Abar - (x.omega.val * etaForm) • (E i).symm originalNativeH) =
      A i Abar - (x.omega.val * etaForm) • diagonal 1 := by
  rw [map_sub, map_smul, actual_raw_Cartan]

include hS in
/-- The original physical reference still satisfies its literal negative
residue equation, with the same ambient reference, angular form and reduction. -/
theorem original_reference_minus_residue :
    ASDReference.NormalReferenceEquation S.bundle S.normalReduction x.omega
      S.angularForm S.ambientReference S.reference := hS.normalReference

variable (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
  (bp : retained949Domain x d n S p)
  (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)))

include hi in
/-- The finite D28 action really is the original atlas isotropy for every
integer, including nonprimitive and order-one cases. -/
theorem retained_D28_integer_deck (k : ℤ) (a : F i) :
    E i (((P).D28.model.native hS hAb).deck i (k : ZMod (Q.D7.native.order i)) a) =
      (S.atlas.charts p).isotropy k (E i a) := by
  rw [(P).D28.model.native_deck_read hS hAb]
  have hh := congrArg (fun j => originalChartNativeDeck x d n S anchor hn Q.D7.charts.beta j
    (k : ZMod (normalized809Family x d n S hn Q.D7.charts.beta j).order) (E i a)) hi
  exact hh.trans (congrArg (fun e : AdjointModel ≃ₗᵢ[ℝ] AdjointModel => e (E i a))
    (Geometry.GG26.originalFiniteIsometry_intCast S.bundle (S.atlas.charts p) k))

variable (z₀ : E4) (hz₀ : z₀ ∈ actualStrictTail S p)
  (haxis : normalProjection z₀ = 0) (D : GG17Data S hS hAb p z₀ hz₀ haxis)

include hi D in
theorem retained_D28_positive_lower (c : ℂ) :
    ((P).D28.model.native hS hAb).deck i 1 ((E i).symm (originalNativeLowerRoot c)) =
      (E i).symm (originalNativeLowerRoot (lowerGeneratorCharacter x.omega * c)) := by
  apply (E i).injective
  have h := retained_D28_integer_deck x d n S hS hAb pos anchor hn Q hReduction i p bp hi
    (1 : ℤ) ((E i).symm (originalNativeLowerRoot c))
  simp only [Int.cast_one, LinearIsometryEquiv.apply_symm_apply] at h ⊢
  exact h.trans (D.original_generator_lower c)

/-- The real pairing on the actual transported lower line is exactly the
real part of its Hermitian pairing; no extra factor two appears. -/
theorem actual_transported_root_pairing (c c' : ℂ) :
    inner ℝ (actualSelectedLower x d S hS hAb anchor hn Q.D7 i p z₀ hz₀ haxis D c)
      (actualSelectedLower x d S hS hAb anchor hn Q.D7 i p z₀ hz₀ haxis D c') =
      (star c * c').re := by
  unfold actualSelectedLower
  rw [LinearIsometryEquiv.inner_map_map, ← nativeHilbertEquiv_inner]
  simp [originalNativeLowerRoot, lowerRoot, root, WithLp.prod_inner_apply,
    rootFlip, real_inner_eq_re_inner, Complex.mul_re]
  <;> ring

/-- The complex structure is confined to the true transported real root
plane and is the actual D28 Cartan bracket there. -/
theorem actual_transported_root_J (c : ℂ) :
    (-1 / 2 : ℝ) • ((P).D28.model.native hS hAb).bracket i
      (actualSelectedCartan x d S hS hAb anchor hn Q.D7 i p z₀ hz₀ haxis D)
      (actualSelectedLower x d S hS hAb anchor hn Q.D7 i p z₀ hz₀ haxis D c) =
    actualSelectedLower x d S hS hAb anchor hn Q.D7 i p z₀ hz₀ haxis D (Complex.I*c) := by
  apply (E i).injective
  rw [map_smul, (P).D28.model.native_bracket hS hAb, selected_bracket_read]
  simp only [actualSelectedCartan, actualSelectedLower, startComparison,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply, startFrame]
  have h := GG17FrameInput.actualFrame_Jroot S hS hAb p z₀ hz₀ D.start.val
    (fixedNativeBox_mono z₀ D.radius_le D.start_small) (originalNativeLowerRoot c)
  rw [originalNativeJroot_lower] at h
  exact h

#print axioms actual_minus_residue
#print axioms original_reference_minus_residue
#print axioms retained_D28_integer_deck
#print axioms retained_D28_positive_lower
#print axioms actual_transported_root_pairing
#print axioms actual_transported_root_J
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030GG38
