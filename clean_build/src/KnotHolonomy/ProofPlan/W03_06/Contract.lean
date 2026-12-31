import KnotHolonomy.SourceRevision20261111.SourceNormalConventionContractDefinitions
import KnotHolonomy.FullContracts20261013.ExceptionalPairing
import KnotHolonomy.FullContracts20261013.ClassicalUnknotNormalization
import KnotHolonomy.FullContracts20261013.FloerObjects
import KnotHolonomy.FullContracts20261013.ClassicalRealization

/-! Byte-faithful actual task03.06 physical defect and full endpoint comparison statement leaf. All original mathematical outputs remain open. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open DifferentialGeometry.Topology
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
universe u

/-- Intrinsic complex tangential curvature on the actual completed surface.
It is a candidate physical curvature, not an independently chosen connection. -/
def SurfaceCurvature {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) : Type := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (p : Completion.Surface d) →
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 2) p) ℂ

/-- The first diagonal entry of the SAME physical curvature extended in the
original regular cover. Every chart and every tangent vector is compared.
Continuous axis extension is an output condition, not a default limit value. A rough Sobolev gauge is not silently promoted to a smooth gauge. -/
def AxisCurvatureRelation {K : Representative} {d : ImmersedDisk K}
    {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
    (F : ASDClosedGraph.TwoForm S.bundle) (Omega : SurfaceCurvature S.completion) : Prop := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  exact ∀ s : Completion.Surface d,
    let C := S.atlas.charts s
    ∃ f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4)
      ASDAdjoint.AdjointModel,
      ContinuousOn f (ASDGeometry.uniformizingSource S.completion nu C.chart) ∧
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart)
        (v : Fin 2 → Model 4),
        f z.val v = C.fiberIsometry z
          (F (ASDAdjoint.coverPoint nu C.chart z)
            (fun i => ASDAdjoint.coverTangent nu C.chart z (v i)))) ∧
      (∀ (p : Completion.Surface d), Completion.surfaceMap d p ∈ C.chart.chart.target →
        let coord := fun q : Completion.Surface d => C.chart.chart.symm (Completion.surfaceMap d q)
        ContMDiffAt (𝓡 2) 𝓘(ℝ,Model 4) ∞ coord p ∧
        ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
          ASDAdjoint.modelMatrix (f (coord p)
            (fun i => mfderiv (𝓡 2) 𝓘(ℝ,Model 4) coord p (v i))) 0 0 = Omega p v)

/-- SU2 has Omega'=-Omega. Thus -i(Omega-Omega')/(2pi) is Im(Omega)/pi.
The actual compact source and its original oriented area are retained. -/
def monopoleDensity {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (Omega : SurfaceCurvature G) (p : PuncturedSource d) : ℝ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let v := fun i : Fin 2 => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p
    (ASDCharacteristicNumbers.sourceBasis p i)
  exact (Omega (Completion.surfaceCore d p) v).im /
    (Real.pi * properSourceReferenceArea d p (ASDCharacteristicNumbers.sourceBasis p))

/-- Actual angular/radial parametrization of an entire completed surface end.
Only t>0 is integrated; the max-extension at t=0 is outside that open region. -/
def surfaceEndParam {K : Representative} (d : ImmersedDisk K) (side : Bool)
    (z : Model 2) : Completion.Surface d :=
  if side then Completion.outerSurfaceEnd d (Circle.exp (z 0), ⟨max (z 1) 0,by change (0 : ℝ) ≤ max (z 1) 0; exact le_max_right _ _⟩)
  else Completion.innerSurfaceEnd d (Circle.exp (z 0), ⟨max (z 1) 0,by change (0 : ℝ) ≤ max (z 1) 0; exact le_max_right _ _⟩)

def endParameterRegion : Set (Model 2) := {z | 0 < z 0 ∧ z 0 < 2 * Real.pi ∧ 0 < z 1}

/-- Signed actual pullback density. The orientation sign is read from the
completed surface's actual top form, so incoming and outgoing ends cannot
silently be given the same boundary orientation. -/
def endMonopoleDensity {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (Omega : SurfaceCurvature G) (side : Bool)
    (z : Model 2) : ℝ := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let p := surfaceEndParam d side z
  let v := fun i : Fin 2 => mfderiv 𝓘(ℝ,Model 2) (𝓡 2) (surfaceEndParam d side) z
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  classical
  exact (if 0 < G.surfaceOrientation.topForm p v then (1 : ℝ) else -1) *
    (Omega p v).im / Real.pi

/-- Integral on the WHOLE completed surface: compact core plus both infinite
cylinders. Their seams and the angular cut have measure zero. No tail is dropped. -/
def fullSurfaceMonopoleIntegral {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (Omega : SurfaceCurvature G) : ℝ :=
  (∫ p, monopoleDensity G Omega p ∂properSourceAreaMeasure d) +
    ∑ side : Bool, ∫ z in endParameterRegion, endMonopoleDensity G Omega side z

def SurfaceIntegrability {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (Omega : SurfaceCurvature G) : Prop := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact Integrable (monopoleDensity G Omega) (properSourceAreaMeasure d) ∧
    ∀ side : Bool,
      ContMDiffOn 𝓘(ℝ,Model 2) (𝓡 2) ∞ (surfaceEndParam d side) {z | 0 < z 1} ∧
      IntegrableOn (endMonopoleDensity G Omega side) endParameterRegion

/-- Actual singular-homology pairing and the actual relative surface class.
No prescribed Euler number or signature is stored as raw data. -/
structure TopologyData {K : Representative} (d : ImmersedDisk K) where
  ambientCycle : ExceptionalPairing.Chain 4 (GlobalBlowup d)
  sourceCycle : ExceptionalPairing.Chain 2 (PuncturedSource d)
  pairing : ExceptionalPairing.IntersectionForm d
  surface : integralSingularHomology 2 (GlobalBlowup d)

namespace TopologyData
variable {K : Representative} {d : ImmersedDisk K} (T : TopologyData d)
def Conditions : Prop :=
  ExceptionalPairing.AmbientFundamentalCycle d T.ambientCycle ∧
  ExceptionalPairing.SourceFundamentalCycle d T.sourceCycle ∧
  ExceptionalPairing.RealizesIntersection d T.ambientCycle T.pairing ∧
  ExceptionalPairing.RepresentsSurfaceClass d T.sourceCycle T.surface

def surfaceEuler : ℤ :=
  ∑ n ∈ Finset.range 3, (-1 : ℤ)^n *
    (Module.finrank ℤ (integralSingularHomology n (PuncturedSource d)) : ℤ)

/-- Bulk term with actual curvature integral kappa, actual relative l,
actual intersection pairing and actual homology Euler/signature data. -/
def bulk {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
    (kappa monopole : ℝ) : ℝ :=
  8 * kappa + 2 * (1 - 4 * omega) * monopole -
    (3 / 2 : ℝ) * ((ExceptionalPairing.eulerCharacteristic d : ℝ) +
      (ExceptionalPairing.signature d T.pairing : ℝ)) +
    (surfaceEuler (d := d) : ℝ) + 8 * omega^2 * (T.pairing T.surface T.surface : ℝ)

/-- Both physical numbers come from ONE actual weak curvature F. The
monopole has its physical axis-curvature definition and normal Euler correction;
the CP line is the ACTUAL DUAL of the native first line, so OmegaCP=-OmegaNative. The actual geometric meridian/Weyl dictionary is a separate supplier; conjugacy alone does not identify these conventions. -/
def PhysicalNumbersRelation {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
    (a : S.Configuration) (kappa monopole : ℝ) : Prop := by
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) :=
    borel (ASDGeometry.Complement S.completion)
  exact ∃ (F : ASDClosedGraph.TwoForm S.bundle) (Omega : SurfaceCurvature S.completion),
    ASDClosedGraph.OriginalCurvatureRepresents S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order a F ∧
    AxisCurvatureRelation S F Omega ∧
    Integrable (ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F) S.measure ∧
    SurfaceIntegrability S.completion Omega ∧
    kappa = (∫ q, ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F q ∂S.measure) ∧
    monopole = -fullSurfaceMonopoleIntegral S.completion Omega +
      2 * omega * (T.pairing T.surface T.surface : ℝ)

/-- Actual completed Fredholm index minus the independently defined physical
bulk term. Neither index nor monopole is assigned from an expected formula. -/
def DefectRelation {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
    (a : S.Configuration) (r : ℝ) : Prop :=
  ∃ (i : ℤ) (kappa monopole : ℝ), S.IndexRelation a i ∧
    PhysicalNumbersRelation T S a kappa monopole ∧
    r = (i : ℝ) - bulk T S kappa monopole

end TopologyData

/-- Literal globally diagonal flat end MODELS in the selected physical frames.
An arbitrary large gauge-equivalent representative is not substituted here:
its integer CS shift would alter the absolute energy normalization. Actual
model existence and zero-CS-lift comparison remain construction outputs. -/
def AbelianBoundary {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) : Prop :=
  ∀ side : Bool,
    KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator

/-- Replacing only the analytic exponential weight leaves the original
nonlinear configuration, equation, bundle and geometric references unchanged. -/
def withWeight {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (delta : Bool → ℝ)
    (phi : ASDGeometry.Complement S.completion → ℝ) : ASDSetup.Raw.{u} d nu omega :=
  { S with delta := delta, weight := phi }

/-- The target knot may use ANY representative in its original knot class.
The working-disk equality is retained explicitly, never replaced by the chosen
analytic target representative alone. -/
def ComparisonOutput (x : TargetSpectralPoint) (d : x.WorkingDisk) (nu : ℕ)
    (S : ASDSetup.Raw.{u} d.disk nu (x.omega : ℝ)) : Prop :=
  ∀ (T : TopologyData d.disk) (C : S.CharacteristicData), T.Conditions → C.Conditions →
    ∀ a : S.Solution,
      T.DefectRelation S a.val
        (ClassicalRealization.TargetClassicalBoundaryCorrection x.m x.hm (x.omega : ℝ) : ℝ)

/-- Delta is chosen below a bound supplied BEFORE delta/phi. This prevents a
vacuous bound chosen after an inadmissible weight and excludes eigenvalue crossings.
The full-cone eventual supplier chooses nu BEFORE the disk. -/
def SmallWeightOutputAt (x : TargetSpectralPoint) (nu : ℕ) : Prop :=
  ∀ (d : x.WorkingDisk) (S : ASDSetup.Raw.{u} d.disk nu (x.omega : ℝ)),
    S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S → AbelianBoundary S →
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ (delta : Bool → ℝ)
      (phi : ASDGeometry.Complement S.completion → ℝ),
      (∀ side, 0 < delta side ∧ delta side < epsilon) →
      (withWeight S delta phi).EndWeightConditions (fun _ => True) →
      ComparisonOutput x d nu (withWeight S delta phi)

/-- The incoming term is the Hermitian inertia of the SAME generated actual
unknot Seifert disk. The outgoing term remains the actual target Gauss form.
The incoming boundary of S is literally unknotRepresentative; no arbitrary
signature integer or unrelated endpoint framing is supplied. -/
def ComparisonWithUnknotOutput
    (U : ClassicalUnknotNormalization.UnknotDiskData)
    (x : TargetSpectralPoint) (d : x.WorkingDisk) (nu : ℕ)
    (S : ASDSetup.Raw.{u} d.disk nu (x.omega : ℝ)) : Prop :=
  ∀ (T : TopologyData d.disk) (C : S.CharacteristicData), T.Conditions → C.Conditions →
    ∀ a : S.Solution,
      T.DefectRelation S a.val
        ((U.signature (x.omega : ℝ) -
          ClassicalRealization.TargetLTSignature x.m x.hm (x.omega : ℝ) - 1 : ℤ) : ℝ)

/-- A numerical adapter only. It does not supply the actual disk or its
all-loop geometric realization, which must be generated in the full output. -/
theorem comparisonWithUnknot_iff
    (U : ClassicalUnknotNormalization.UnknotDiskData)
    (x : TargetSpectralPoint) (d : x.WorkingDisk) (nu : ℕ)
    (S : ASDSetup.Raw.{u} d.disk nu (x.omega : ℝ)) :
    ComparisonWithUnknotOutput U x d nu S ↔ ComparisonOutput x d nu S := by
  simp only [ComparisonWithUnknotOutput, ComparisonOutput,
    ClassicalUnknotNormalization.UnknotDiskData.signature_eq_zero,
    ClassicalRealization.TargetClassicalBoundaryCorrection]

/-- Same original cone and small-weight order, with the generated incoming
geometric normalization retained throughout the analytic comparison. -/
def SmallWeightWithUnknotOutputAt
    (U : ClassicalUnknotNormalization.UnknotDiskData)
    (x : TargetSpectralPoint) (nu : ℕ) : Prop :=
  ∀ (d : x.WorkingDisk) (S : ASDSetup.Raw.{u} d.disk nu (x.omega : ℝ)),
    S.GeometryConditions → ASDNormalConventions.PositiveNormalConvention S → AbelianBoundary S →
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ (delta : Bool → ℝ)
      (phi : ASDGeometry.Complement S.completion → ℝ),
      (∀ side, 0 < delta side ∧ delta side < epsilon) →
      (withWeight S delta phi).EndWeightConditions (fun _ => True) →
      ComparisonWithUnknotOutput U x d nu (withWeight S delta phi)

theorem smallWeightWithUnknot_iff
    (U : ClassicalUnknotNormalization.UnknotDiskData)
    (x : TargetSpectralPoint) (nu : ℕ) :
    SmallWeightWithUnknotOutputAt.{u} U x nu ↔ SmallWeightOutputAt.{u} x nu := by
  simp only [SmallWeightWithUnknotOutputAt, SmallWeightOutputAt, comparisonWithUnknot_iff]

/-- Joint generated geometric normalization and actual endpoint comparison.
The same U is used at every frequency and for every original working disk.
No proof of this construction or analytic comparison is claimed here. -/
def GeometricIncomingNormalizationOutput : Prop :=
  ∃ U : ClassicalUnknotNormalization.UnknotDiskData,
    U.AllLoopPairingRealization ∧
      ∀ x : TargetSpectralPoint, ∃ N : ℕ, ∀ nu : ℕ, N ≤ nu → 0 < nu →
        (∃ ell : ℕ, (nu : ℝ) * (x.omega : ℝ) = ell) →
          SmallWeightWithUnknotOutputAt.{u} U x nu

namespace Task0306
/-- Classical and 4D geometric suppliers are explicit separate upstream edges. -/
def Input : Prop := ClassicalRealization.Task0306.Input ∧ ExceptionalPairing.Output

def Output : Prop :=
  ClassicalRealization.Task0306.ClassicalOutput ∧ GeometricIncomingNormalizationOutput.{u}

/-- Exact logical assembly of the two independently supplied outputs. This
adds no premise to the original Task0306.Contract and proves no supplier. -/
theorem output_of_classical_and_geometric
    (classicalOutput : ClassicalRealization.Task0306.ClassicalOutput)
    (geometricOutput : GeometricIncomingNormalizationOutput.{u}) : Output.{u} :=
  ⟨classicalOutput, geometricOutput⟩

def Contract : Prop := Input → Output.{u}
end Task0306
end KnotHolonomy.FullContracts20261013.EndpointIndexContracts
