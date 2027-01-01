import P044SelectedSurfaceCurvature

/-! Original P044 PH03: the whole global half colour-root curvature on
the actual compact GP03 fixed surface. The original theta data is fixed
through hReduction; neither the construction nor any field takes a late
solution. All original and selected retained charts, true tangent slots,
both actual caps, original frames, deck actions, D31, and D33 are read. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open EndpointIndexContracts ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceActualDeckCurvature SourceIdentityHeatCurvature SourceActualDeckCharacter SourceCliffordTrace
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG13Physical P026OriginalContext GG28Construction P026Connection P030Original
open P026SelectedDerivative P044NativeSurface P044SurfaceExtension P044NativeColour
open P044SelectedSurface P044CartanFrame GP031050
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance ph03AttachmentTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance ph03AttachmentMeasurable : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance ph03AttachmentBorel : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "E" => selectedCoordinates x d n S hS hAb anchor hn Q.D7
local notation "V2" => EuclideanSpace ℝ (Fin 2)

/- Each predicate preserves the complete original field type while
keeping the record elaborator from expanding the same large native parents. -/
def PH03Field_fixedOmega
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)
  (Omega_cp c_form : SigmaCurvature x d n S) : Prop :=
  Omega_cp = P044GlobalColour.Omega_cp x d n S hS

def PH03Field_fixedCForm
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)
  (Omega_cp c_form : SigmaCurvature x d n S) : Prop :=
  c_form = P044GlobalColour.c_form x d n S hS

def PH03Field_normalization
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)
  (Omega_cp c_form : SigmaCurvature x d n S) : Prop :=
  ∀ (y : Sigma x d n S) (v : Fin 2 → V2),
  c_form y v = Complex.I * Omega_cp y v / (2 * (Real.pi : ℂ))

def PH03Field_allOriginalCharts
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)
  (Omega_cp c_form : SigmaCurvature x d n S) : Prop :=
  ∀ (s p : Completion.Surface d.disk),
  Completion.surfaceMap d.disk p ∈ (S.atlas.charts s).chart.chart.target →
  ∀ (v : Fin 2 → V2),
    modelMatrix (surfaceCoefficient x d n S hS s p v) 0 0 =
      nativeOriginalSurfaceCurvature x d n S hS p v

def PH03Field_retained
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)
  (Omega_cp c_form : SigmaCurvature x d n S) : Prop :=
  ∀ (r : Retained x d n S) (v : Fin 2 → V2),
  Omega_cp (retainedInDivisor x d S.completion r)
    (fun j => retainedDerivative x d n S r (v j)) =
    -(nativeOriginalSurfaceCurvature x d n S hS r.val
      (fun j => surfaceSubtypeDerivative x d n S r (v j)))

def PH03Field_capZero
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)
  (Omega_cp c_form : SigmaCurvature x d n S) : Prop :=
  ∀ (y : Sigma x d n S),
  y.val ∈ Set.range (leftInclusion (actualTwoCapOverlap x d S.completion)) → Omega_cp y = 0

def PH03Field_flatSelectedCaps
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)
  (Omega_cp c_form : SigmaCurvature x d n S) : Prop :=
  ∀ (i : Q.D7.native.Chart),
  P026Curvature.isCapIndex x d S (Q.D7.charts.finite.index i) →
  ∀ (z : E4) (v : Fin 2 → E4),
    colourOmega x d n S hS hAb pos anchor hn Q hReduction D38 i z v = 0

def PH03Field_allSelected
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)
  (Omega_cp c_form : SigmaCurvature x d n S) : Prop :=
  ∀ (i : Q.D7.native.Chart) (s : Completion.Surface d.disk)
  (a : retained949Domain x d n S s),
  Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨s,a⟩)) →
  ∀ (r : Retained x d n S),
  Completion.surfaceMap d.disk r.val ∈ (S.atlas.charts s).chart.chart.target →
  ∀ (v : Fin 2 → V2),
  retained950NativeGauge (retained984Weight x d n S s a.val)
    (surfaceCoordinate x d n S s r.val) ∈ Q.D7.native.domain i →
  Omega_cp (retainedInDivisor x d S.completion r)
    (fun j => retainedDerivative x d n S r (v j)) =
    colourOmega x d n S hS hAb pos anchor hn Q hReduction D38 i
      (retained950NativeGauge (retained984Weight x d n S s a.val)
        (surfaceCoordinate x d n S s r.val))
      (fun j => retained950NativeGauge (retained984Weight x d n S s a.val)
        (surfaceCoordinateDerivative x d n S s r.val
          (surfaceSubtypeDerivative x d n S r (v j))))

def PH03Field_everyAxisPoint
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)
  (Omega_cp c_form : SigmaCurvature x d n S) : Prop :=
  ∀ (i : Q.D7.native.Chart) (s : Completion.Surface d.disk)
  (a : retained949Domain x d n S s),
  Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨s,a⟩)) →
  ∀ (z : Model 4), z ∈ Q.D7.native.domain i →
  normalProjection ((retained950NativeGauge (retained984Weight x d n S s a.val)).symm z) = 0 →
  ∃ r : Retained x d n S,
    Completion.surfaceMap d.disk r.val ∈ (S.atlas.charts s).chart.chart.target ∧
    z = retained950NativeGauge (retained984Weight x d n S s a.val)
      (surfaceCoordinate x d n S s r.val) ∧
    (Q.D7.charts.chart i).projection z = (retainedInDivisor x d S.completion r).val

def PH03Field_sameThetaCurvature
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)
  (Omega_cp c_form : SigmaCurvature x d n S) : Prop :=
  ∀ (i : Q.D7.native.Chart) (s : Completion.Surface d.disk)
  (a : retained949Domain x d n S s),
  Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨s,a⟩)) →
  ∀ (p : Completion.Surface d.disk) (v : Fin 2 → V2),
  retained950NativeGauge (retained984Weight x d n S s a.val)
    (surfaceCoordinate x d n S s p) ∈ Q.D7.native.domain i →
  selectedSurfaceCoefficient x d n S hS hAb pos anchor hn Q hReduction i s a p v =
    surfaceCoefficient x d n S hS s p v

def PH03Field_frameInvariant
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)
  (Omega_cp c_form : SigmaCurvature x d n S) : Prop :=
  ∀ (s t : Completion.Surface d.disk)
  (F : OrbifoldTransition S.bundle (S.atlas.charts s) (S.atlas.charts t))
  (z : Model 4), z ∈ F.change.source → normalProjection z = 0 →
  ∀ T : AdjointModel, modelMatrix (F.linear z T) 0 0 = modelMatrix T 0 0

def PH03Field_normalizedFrameInvariant
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)
  (Omega_cp c_form : SigmaCurvature x d n S) : Prop :=
  ∀ (s t : Completion.Surface d.disk)
  (a : retained949Domain x d n S s) (b : retained949Domain x d n S t)
  (A : P026GG28RetainedGlue.FixedArrow x d n S hn Q.D7.charts.beta s t a b)
  (z : E4), z ∈ A.base.source → normalProjection (A.sourceGauge.symm z) = 0 →
  ∀ T : AdjointModel, modelMatrix (A.transition z T) 0 0 = modelMatrix T 0 0

def PH03Field_deckInvariant
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)
  (Omega_cp c_form : SigmaCurvature x d n S) : Prop :=
  ∀ (i : Q.D7.native.Chart) (s : Completion.Surface d.disk)
  (a : retained949Domain x d n S s),
  Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨s,a⟩)) →
  ∀ (k : ℤ) (z : E4), z ∈ Q.D7.native.domain i → ∀ v : Fin 2 → E4,
  colourOmega x d n S hS hAb pos anchor hn Q hReduction D38 i
    (Q.D7.native.deck i (k : ZMod (Q.D7.native.order i)) z)
    (fun j => Q.D7.native.deckDerivative i (k : ZMod (Q.D7.native.order i)) z (v j)) =
    colourOmega x d n S hS hAb pos anchor hn Q hReduction D38 i z v

def PH03Field_actualSurfaceFixed
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)
  (Omega_cp c_form : SigmaCurvature x d n S) : Prop :=
  ∀ (s p : Completion.Surface d.disk),
  Completion.surfaceMap d.disk p ∈ (S.atlas.charts s).chart.chart.target →
  ∀ (v : Fin 2 → V2) (k : ℤ),
  (S.atlas.charts s).isotropy k (surfaceCoefficient x d n S hS s p v) =
    surfaceCoefficient x d n S hS s p v

def PH03Field_halfRoot
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)
  (Omega_cp c_form : SigmaCurvature x d n S) : Prop :=
  ∀ (s : Completion.Surface d.disk) (r : Retained x d n S),
  Completion.surfaceMap d.disk r.val ∈ (S.atlas.charts s).chart.chart.target →
  ∀ v : Fin 2 → V2,
  complexRootFrame * adjointComplex (surfaceCoefficient x d n S hS s r.val
    (fun j => surfaceSubtypeDerivative x d n S r (v j))) * complexRootInverse =
    rootScaledCurvature (Omega_cp (retainedInDivisor x d S.completion r)
      (fun j => retainedDerivative x d n S r (v j)))

def PH03Field_selectedAxisHalf
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)
  (Omega_cp c_form : SigmaCurvature x d n S) : Prop :=
  ∀ (i : Q.D7.native.Chart) (s : Completion.Surface d.disk)
  (a : retained949Domain x d n S s),
  Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨s,a⟩)) →
  ∀ (normal : Bool) (z : E4), z ∈ Q.D7.native.domain i →
  normalProjection ((retained950NativeGauge (retained984Weight x d n S s a.val)).symm z) = 0 →
  complexRootFrame * adjointComplex ((selectedCoordinates x d n S hS hAb anchor hn Q.D7) i ((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction).D32.axisPair i s a z normal)) * complexRootInverse =
    rootScaledCurvature (axisOmega x d n S hS hAb pos anchor hn Q hReduction D38 i s a z normal)

def PH03Field_sameConnection
  (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
  (D38 : GG38Data x d n S hS hAb pos anchor hn Q hReduction)
  (Omega_cp c_form : SigmaCurvature x d n S) : Prop :=
  ∀ (i : Q.D7.native.Chart) (s : Completion.Surface d.disk)
  (a : retained949Domain x d n S s),
  Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨s,a⟩)) →
  ∀ (f : E4 → AdjointModel) (z v : E4), DifferentiableAt ℝ f z →
  (selectedCoordinates x d n S hS hAb anchor hn Q.D7) i ((P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction).D31.ordered i
    (rankZero x d S hS hAb anchor hn Q.D7 i
      (P030GG38.retainedSectionRead x d n S hS hAb anchor hn Q i s a f))
    (retained950NativeGauge (retained984Weight x d n S s a.val) z)
    ![retained950NativeGauge (retained984Weight x d n S s a.val) v]) =
      localDerivative (retainedCoefficients x d S hS s) f z v

/-- The literal complete PH03 output on the original fixed inputs. -/
structure PH03Data where
  fixedOmega : PH03Field_fixedOmega x d n S hS hAb pos anchor hn Q hReduction D38
    (P044GlobalColour.Omega_cp x d n S hS) (P044GlobalColour.c_form x d n S hS)
  fixedCForm : PH03Field_fixedCForm x d n S hS hAb pos anchor hn Q hReduction D38
    (P044GlobalColour.Omega_cp x d n S hS) (P044GlobalColour.c_form x d n S hS)
  normalization : PH03Field_normalization x d n S hS hAb pos anchor hn Q hReduction D38
    (P044GlobalColour.Omega_cp x d n S hS) (P044GlobalColour.c_form x d n S hS)
  allOriginalCharts : PH03Field_allOriginalCharts x d n S hS hAb pos anchor hn Q hReduction D38
    (P044GlobalColour.Omega_cp x d n S hS) (P044GlobalColour.c_form x d n S hS)
  retained : PH03Field_retained x d n S hS hAb pos anchor hn Q hReduction D38
    (P044GlobalColour.Omega_cp x d n S hS) (P044GlobalColour.c_form x d n S hS)
  capZero : PH03Field_capZero x d n S hS hAb pos anchor hn Q hReduction D38
    (P044GlobalColour.Omega_cp x d n S hS) (P044GlobalColour.c_form x d n S hS)
  flatSelectedCaps : PH03Field_flatSelectedCaps x d n S hS hAb pos anchor hn Q hReduction D38
    (P044GlobalColour.Omega_cp x d n S hS) (P044GlobalColour.c_form x d n S hS)
  allSelected : PH03Field_allSelected x d n S hS hAb pos anchor hn Q hReduction D38
    (P044GlobalColour.Omega_cp x d n S hS) (P044GlobalColour.c_form x d n S hS)
  everyAxisPoint : PH03Field_everyAxisPoint x d n S hS hAb pos anchor hn Q hReduction D38
    (P044GlobalColour.Omega_cp x d n S hS) (P044GlobalColour.c_form x d n S hS)
  sameThetaCurvature : PH03Field_sameThetaCurvature x d n S hS hAb pos anchor hn Q hReduction D38
    (P044GlobalColour.Omega_cp x d n S hS) (P044GlobalColour.c_form x d n S hS)
  frameInvariant : PH03Field_frameInvariant x d n S hS hAb pos anchor hn Q hReduction D38
    (P044GlobalColour.Omega_cp x d n S hS) (P044GlobalColour.c_form x d n S hS)
  normalizedFrameInvariant : PH03Field_normalizedFrameInvariant x d n S hS hAb pos anchor hn Q hReduction D38
    (P044GlobalColour.Omega_cp x d n S hS) (P044GlobalColour.c_form x d n S hS)
  deckInvariant : PH03Field_deckInvariant x d n S hS hAb pos anchor hn Q hReduction D38
    (P044GlobalColour.Omega_cp x d n S hS) (P044GlobalColour.c_form x d n S hS)
  actualSurfaceFixed : PH03Field_actualSurfaceFixed x d n S hS hAb pos anchor hn Q hReduction D38
    (P044GlobalColour.Omega_cp x d n S hS) (P044GlobalColour.c_form x d n S hS)
  halfRoot : PH03Field_halfRoot x d n S hS hAb pos anchor hn Q hReduction D38
    (P044GlobalColour.Omega_cp x d n S hS) (P044GlobalColour.c_form x d n S hS)
  selectedAxisHalf : PH03Field_selectedAxisHalf x d n S hS hAb pos anchor hn Q hReduction D38
    (P044GlobalColour.Omega_cp x d n S hS) (P044GlobalColour.c_form x d n S hS)
  sameConnection : PH03Field_sameConnection x d n S hS hAb pos anchor hn Q hReduction D38
    (P044GlobalColour.Omega_cp x d n S hS) (P044GlobalColour.c_form x d n S hS)

namespace PH03Data
variable {x d n S hS hAb pos anchor hn Q hReduction D38}
/-- The identical fixed GP03 geometry, as in the original PH01 fixed-polynomial interface. -/
def geometry (_D : PH03Data x d n S hS hAb pos anchor hn Q hReduction D38) :
    GP03Data x d n S hn Q.D7 := GP03.actual x d n S hn Q.D7

/-- The global scalar is fixed by construction, rather than a free record payload. -/
def Omega_cp (_D : PH03Data x d n S hS hAb pos anchor hn Q hReduction D38) :
    SigmaCurvature x d n S := P044GlobalColour.Omega_cp x d n S hS

def c_form (_D : PH03Data x d n S hS hAb pos anchor hn Q hReduction D38) :
    SigmaCurvature x d n S := P044GlobalColour.c_form x d n S hS
end PH03Data

def PH03Data.ofGG38 : PH03Data x d n S hS hAb pos anchor hn Q hReduction D38 where
  fixedOmega := rfl
  fixedCForm := rfl
  normalization := P044GlobalColour.normalization x d n S hS
  allOriginalCharts := surfaceCoefficient_scalar x d n S hS
  retained := P044GlobalColour.retained_negative_native x d n S hS
  capZero := P044GlobalColour.caps_zero x d n S hS hAb
  flatSelectedCaps := colourOmega_flat_cap x d n S hS hAb pos anchor hn Q hReduction D38
  allSelected := P044GlobalColour.all_selected_native_readback x d n S hS hAb pos anchor hn Q hReduction D38
  everyAxisPoint := every_retained_axis_point x d n S anchor hn Q
  sameThetaCurvature := selectedSurfaceCoefficient_eq x d n S hS hAb pos anchor hn Q hReduction
  frameInvariant := original_transition_Cartan_axis x d n S hS
  normalizedFrameInvariant := normalized_retained_transition_Cartan x d n S hS hn Q.D7.charts.beta
  deckInvariant := colourOmega_retained_deck x d n S hS hAb pos anchor hn Q hReduction D38
  actualSurfaceFixed := surfaceCoefficient_fixed x d n S hS
  halfRoot := by
    intro s r hp v
    rw [P044GlobalColour.retained_negative_native]
    exact surface_root_similarity x d n S hS s r.val hp
      (fun j => surfaceSubtypeDerivative x d n S r (v j))
  selectedAxisHalf := actual_axis_root_similarity x d n S hS hAb pos anchor hn Q hReduction D38
  sameConnection := P030GG38.retained_D31_same_original x d n S hS hAb pos anchor hn Q hReduction

/-- Complete canonical original constructor, on the unchanged same theta
and GG38 parents, before each late represented solution. -/
def PH03Data.ofOriginal :
    PH03Data x d n S hS hAb pos anchor hn Q hReduction
      (GG38Data.ofOriginal x d n S hS hAb pos anchor hn Q hReduction) :=
  PH03Data.ofGG38 x d n S hS hAb pos anchor hn Q hReduction
    (GG38Data.ofOriginal x d n S hS hAb pos anchor hn Q hReduction)

#print axioms PH03Data.ofGG38
#print axioms PH03Data.ofOriginal
end KnotHolonomy.ContractRevision20261117.SourceForward0306
