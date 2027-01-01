import P046CutoffApplication
import P046SymbolTranslates
import P046TransposeFiniteSymbol
import MatrixUniformBounds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open MeasureTheory Set Function
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier
open P038.SignedFourier P038.MatrixUniformBounds

namespace P046.SymbolTranslation

open I07FourierCore SymbolOperator

/-- The literal fixed-profile coordinate change, whose derivative is the
identity. Frequency and fibre coordinates are unchanged. -/
def translatePoint {d : ℕ} (y : Point d) (x : Point d) : Point d := x-y

theorem translatePoint_hasFDerivAt {d : ℕ} (y x : Point d) :
    HasFDerivAt (translatePoint y) (ContinuousLinearMap.id ℝ (Point d)) x := by
  exact (hasFDerivAt_id x).sub_const y

theorem translatePoint_fderiv {d : ℕ} (y x : Point d) :
    fderiv ℝ (translatePoint y) x = ContinuousLinearMap.id ℝ (Point d) :=
  (translatePoint_hasFDerivAt y x).fderiv

theorem mem_original_translatedCarrier {d : ℕ} (K : Set (Point d)) (y x : Point d) :
    x ∈ translatedCarrier K y ↔ x-y ∈ K := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
  · intro hx
    exact ⟨x-y, hx, sub_add_cancel x y⟩

theorem original_translatedCarrier_volume {d : ℕ} (K : Set (Point d)) (y : Point d) :
    volume (translatedCarrier K y) = volume K := by
  have hs : translatedCarrier K y = (fun z => z + (-y)) ⁻¹' K := by
    ext x
    simpa only [Set.mem_preimage, sub_eq_add_neg] using mem_original_translatedCarrier K y x
  rw [hs, measure_preimage_add_right]

theorem original_translatedCarrier_real_volume {d : ℕ} (K : Set (Point d)) (y : Point d) :
    volume.real (translatedCarrier K y) = volume.real K := by
  exact congrArg ENNReal.toReal (original_translatedCarrier_volume K y)

/-- The original CP007 translated carrier and a literal translated value.
The finite derivative order and bound are the same stored profile data. -/
def finiteTranslated {d r t : ℕ} {s : ℤ} (a : FiniteSymbol d r t s) (y : Point d) :
    FiniteSymbol d r t s where
  value x η := a.value (x-y) η
  carrier := translatedCarrier a.carrier y
  compact := translatedCarrier_compact a.carrier a.compact y
  continuous := a.continuous.comp
    (f := fun p : Point d × Point d => (p.1-y,p.2))
    ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  smooth η := (a.smooth η).comp (contDiff_id.sub contDiff_const)
  support η := by
    apply closure_minimal _ (translatedCarrier_compact a.carrier a.compact y).isClosed
    intro x hx
    exact ⟨x-y, a.support η (subset_tsupport (fun z => a.value z η) hx), sub_add_cancel x y⟩
  bound := a.bound
  nonneg := a.nonneg
  jets η n hn x hx := by
    rw [iteratedFDeriv_comp_sub (f := fun z => a.value z η) n y x]
    exact a.jets η n hn (x-y) ((mem_original_translatedCarrier a.carrier y x).mp hx)
  reality x η v := a.reality (x-y) η v

theorem finiteTranslated_value {d r t : ℕ} {s : ℤ}
    (a : FiniteSymbol d r t s) (y x η : Point d) :
    (finiteTranslated a y).value x η = a.value (x-y) η := rfl

theorem finiteTranslated_fourierBound {d r t : ℕ} {s : ℤ}
    (a : FiniteSymbol d r t s) (y : Point d) :
    (finiteTranslated a y).fourierBound = a.fourierBound := by
  simp only [FiniteSymbol.fourierBound, finiteTranslated, original_translatedCarrier_real_volume]

theorem finiteTranslated_normBound {d r t : ℕ} {s : ℤ}
    (a : FiniteSymbol d r t s) (y : Point d) :
    (finiteTranslated a y).normBound = a.normBound := by
  simp only [FiniteSymbol.normBound, finiteTranslated_fourierBound]

/-- One profile constant works for every translation on the literal signed
Sobolev completions, for every integer s. -/
theorem finiteTranslated_operator_uniform {d r t : ℕ} {s : ℤ}
    (a : FiniteSymbol d r t s) (y : Point d) (u : Chart d r s) :
    ‖(finiteTranslated a y).operator u‖ ≤ a.normBound * ‖u‖ := by
  simpa only [finiteTranslated_normBound] using (finiteTranslated a y).operator_bound u

theorem finiteTranslated_realTranspose_uniform {d r t : ℕ} (s : ℤ)
    (a : FiniteSymbol d r t (-s-1)) (y : Point d) (u : Chart d t s) :
    ‖(finiteTranslated a y).realTranspose s u‖ ≤
      (inverseBound (s+1) * forwardBound (-s) * a.normBound *
        inverseBound (-s-1) * forwardBound s) * ‖u‖ := by
  simpa only [finiteTranslated_normBound] using (finiteTranslated a y).realTranspose_bound s u

end P046.SymbolTranslation

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P046Physical
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge NativeFiniteJets
open P038Geometry P038Commutator P046.SymbolMatrix P046.SymbolFourier I07FourierCore

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "A" => Q.D7.native
open P038.Cutoffs P046.SymbolTranslation
local notation "CC" => originalComplexLeading x d n S hS hAb pos anchor hn Q hReduction
local notation "ZZ" => originalComplexZero x d n S hS hAb pos anchor hn Q hReduction
local notation "ρ" => P046.CutoffGeometry.highFrequency 4

/-- The fixed profile is the actual same-Q coefficient/cutoff profile.
Its translates use the very same finite budget and the original CP007 carrier. -/
def original_middle_translated_qFinite (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (s : ℤ) (y : E4) :
    P046.SymbolOperator.FiniteSymbol 4 12 12 s :=
  finiteTranslated (original_middle_qFinite x d n S hS hAb pos anchor hn Q hReduction i c s) y

def original_middle_translated_bFinite (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (s : ℤ) (y : E4) :
    P046.SymbolOperator.FiniteSymbol 4 12 12 s :=
  finiteTranslated (original_middle_bFinite x d n S hS hAb pos anchor hn Q hReduction i c s) y

theorem original_middle_translated_qFinite_value (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (s : ℤ) (y z η : E4) :
    (original_middle_translated_qFinite x d n S hS hAb pos anchor hn Q hReduction i c s y).value z η =
      P046.Composition.action 12
        (q (fun j w => CC i j (w-y)) (fun w => c.middle.value (w-y)) ρ z η) := rfl

theorem original_middle_translated_bFinite_value (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (s : ℤ) (y z η : E4) :
    (original_middle_translated_bFinite x d n S hS hAb pos anchor hn Q hReduction i c s y).value z η =
      P046.Composition.action 12
        (b (fun j w => CC i j (w-y)) (fun w => ZZ i (w-y)) (fun w => c.middle.value (w-y)) ρ z η) := by
  rw [P046.SymbolTranslates.b_translated]
  rfl

theorem original_middle_translated_q_operator_uniform (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (s : ℤ) (y : E4) (v : Chart 4 12 s) :
    ‖(original_middle_translated_qFinite x d n S hS hAb pos anchor hn Q hReduction i c s y).operator v‖ ≤
      (original_middle_qFinite x d n S hS hAb pos anchor hn Q hReduction i c s).normBound * ‖v‖ :=
  finiteTranslated_operator_uniform _ y v

theorem original_middle_translated_b_operator_uniform (i : (A).Chart) {K : Set E4}
    (c : NestedCutoffs A i K) (s : ℤ) (y : E4) (v : Chart 4 12 s) :
    ‖(original_middle_translated_bFinite x d n S hS hAb pos anchor hn Q hReduction i c s y).operator v‖ ≤
      (original_middle_bFinite x d n S hS hAb pos anchor hn Q hReduction i c s).normBound * ‖v‖ :=
  finiteTranslated_operator_uniform _ y v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046Physical
