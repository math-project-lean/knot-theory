import KnotHolonomy.ContractRevision20261114.ActualCapProductGammaLinearRepresentation075
import KnotHolonomy.ContractRevision20261114.ActualLowerCoefficientExterior027

/-!
SOURCE-FIRST / UNBUILT; actual027 verification is pending.
Child Lean/import/probe/compiler/guard0.

A C-valued auxiliary form uses the literal SAME actual cap interior,
charts and tangent slots. Its coefficient embedding lands in the OLD012
AdjointModel product forms, with pointwise value EXACT original lowerNative.
The C-coordinate/assembled-D/base-Gamma definitions below are explicit
finite formulas, not opaque smoothness or commuting-square assumptions.
Actual027 coefficient calculus + original chart open targets produce
smoothness and D compatibility; base-Gamma compatibility is direct all-slot
evaluation. Signed i-action is ORIGINAL J=-ad(H)/2 ONLY on the lower image.
No ComplexModule is installed on full AdjointModel. No original curved
native-D, associated bundle across the coarse axis, physical holonomy/
character, primitive, measure or PD identification follows from this leaf.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261114.ActualCapLowerCoefficientEmbedding028
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114.ActualCapInteriorProductForms075
open KnotHolonomy.ContractRevision20261114.ActualCapProductChartExteriorNaturality075
open KnotHolonomy.ContractRevision20261114.ActualCapProductGammaRawPullback075
open KnotHolonomy.ContractRevision20261114.ActualCapInteriorCyclicHcComplexRepresentation074
open KnotHolonomy.ContractRevision20261114.LowerRootNative057
open KnotHolonomy.ContractRevision20261114.ActualLowerCoefficientExterior027

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

-- Auxiliary C coefficient carrier, with the SAME actual base and slots.
private abbrev ComplexRaw (k : ℕ) : Type :=
  letI := capInteriorEuclideanChartedSpace x d n hn
  (p : ActualCapInterior x d n hn) → TangentSpace 𝓘(ℝ,E4) p [⋀^Fin k]→L[ℝ] ℂ

private def complexCoordinate (k : ℕ) (A : ComplexRaw x d n hn k)
    (p : ActualCapInterior x d n hn) (z : E4) : E4 [⋀^Fin k]→L[ℝ] ℂ := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let c := chartAt E4 p
  exact (A (c.symm z)).compContinuousLinearMap
    ((mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c.symm z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)

private def ComplexSmooth (k : ℕ) (A : ComplexRaw x d n hn k) : Prop :=
  letI := capInteriorEuclideanChartedSpace x d n hn
  ∀ p : ActualCapInterior x d n hn,
    ContDiffOn ℝ ∞ (complexCoordinate x d n hn k A p) (chartAt E4 p).target

private def complexAssembledD (k : ℕ) (A : ComplexRaw x d n hn k) :
    ComplexRaw x d n hn (k + 1) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  exact fun p =>
    (extDerivWithin (complexCoordinate x d n hn k A p)
      (chartAt E4 p).target ((chartAt E4 p) p)).compContinuousLinearMap
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) ((chartAt E4 p) p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) (chartAt E4 p) p))

private def complexGammaRaw (k : ℕ) (g : Multiplicative (ZMod n))
    (A : ComplexRaw x d n hn k) : ComplexRaw x d n hn k := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  let σ := capInteriorCyclicHomeomorphRepresentation x d n hn (g⁻¹)
  exact fun p => (A (σ p)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) σ p)

-- Raw tangent forms use their ORIGINAL topological/additive/module
-- dictionaries. Recover the SAME scalar coefficient isometry from the
-- qualified027 Fin0 normed operator, with canonical norm-one empty packing.
private def lowerValueIsometry : ℂ →ₗᵢ[ℝ] AdjointModel :=
  ((ContinuousAlternatingMap.constOfIsEmptyLIE (𝕜 := ℝ) (E := E4) (F := AdjointModel) (ι := Fin 0)).symm.toLinearIsometry).comp
    ((lowerCoefficientCAM (E := E4) 0).comp
      (ContinuousAlternatingMap.constOfIsEmptyLIE (𝕜 := ℝ) (E := E4) (F := ℂ) (ι := Fin 0)).toLinearIsometry)

private def lowerValueCLM : ℂ →L[ℝ] AdjointModel := lowerValueIsometry.toContinuousLinearMap

private theorem lowerValueCLM_apply (z : ℂ) : lowerValueCLM z = lowerNative z := by
  rfl

/-- The SAME actual cap and old Adjoint raw Pi carrier; pointwise ONLY
original lowerNative. The C coefficient carrier is explicit auxiliary data. -/
def capLowerRawEmbedding (k : ℕ) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    ((p : ActualCapInterior x d n hn) → TangentSpace 𝓘(ℝ,E4) p [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℝ]
      ((p : ActualCapInterior x d n hn) → TangentSpace 𝓘(ℝ,E4) p [⋀^Fin k]→L[ℝ] AdjointModel) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  exact
    { toFun := fun A p => lowerValueCLM.compContinuousAlternatingMap (A p)
      map_add' := by
        intro A B
        funext p
        apply ContinuousAlternatingMap.ext
        intro v
        change lowerValueCLM (A p v + B p v) = lowerValueCLM (A p v) + lowerValueCLM (B p v)
        exact lowerValueCLM.map_add _ _
      map_smul' := by
        intro r A
        funext p
        apply ContinuousAlternatingMap.ext
        intro v
        change lowerValueCLM (r • A p v) = r • lowerValueCLM (A p v)
        exact lowerValueCLM.map_smul r _ }

private theorem lower_coordinate (k : ℕ) (A : ComplexRaw x d n hn k)
    (p : ActualCapInterior x d n hn) :
    capProductCoordinateForm x d n hn k (capLowerRawEmbedding x d n hn k A) p =
      fun z => lowerCoefficientCAM (E := E4) k (complexCoordinate x d n hn k A p z) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  funext z
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

/-- Actual smooth/D/Gamma/J coefficient adapter. hA is the genuine
C-valued TEST-FORM chart criterion; original actual open targets supply
unique differentiation. No wanted adapter/flatness/character is assumed. -/
theorem capLowerRawEmbedding_calculus (k : ℕ) (A : ComplexRaw x d n hn k)
    (hA : ComplexSmooth x d n hn k A) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    CapProductFormSmooth x d n hn k (capLowerRawEmbedding x d n hn k A) ∧
      (∀ p : ActualCapInterior x d n hn,
        capProductGlobalD x d n hn k (capLowerRawEmbedding x d n hn k A) p =
          capLowerRawEmbedding x d n hn (k + 1) (complexAssembledD x d n hn k A) p) ∧
      (∀ (g : Multiplicative (ZMod n)) (p : ActualCapInterior x d n hn),
        capProductGammaRawPullback x d n hn k g (capLowerRawEmbedding x d n hn k A) p =
          capLowerRawEmbedding x d n hn k (complexGammaRaw x d n hn k g A) p) ∧
      (∀ (p : ActualCapInterior x d n hn) (v : Fin k → TangentSpace 𝓘(ℝ,E4) p),
        signedRootJ (capLowerRawEmbedding x d n hn k A p v) =
          capLowerRawEmbedding x d n hn k (fun q => Complex.I • A q) p v) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  have hS : CapProductFormSmooth x d n hn k (capLowerRawEmbedding x d n hn k A) := by
    intro p
    rw [lower_coordinate]
    exact (lowerCoefficientCAM_smooth_exterior (E := E4) k (complexCoordinate x d n hn k A p)
      (chartAt E4 p).target (chartAt E4 p).open_target.uniqueDiffOn (hA p)).1
  have hD : ∀ p : ActualCapInterior x d n hn,
      capProductGlobalD x d n hn k (capLowerRawEmbedding x d n hn k A) p =
        capLowerRawEmbedding x d n hn (k + 1) (complexAssembledD x d n hn k A) p := by
    intro p
    let c := chartAt E4 p
    let z := c p
    let U := c.target
    let L := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c p)
    have hz : z ∈ U := c.map_source (mem_chart_source E4 p)
    have he := (lowerCoefficientCAM_smooth_exterior (E := E4) k (complexCoordinate x d n hn k A p)
      U c.open_target.uniqueDiffOn (hA p)).2 z hz
    change (extDerivWithin (capProductCoordinateForm x d n hn k
        (capLowerRawEmbedding x d n hn k A) p) U z).compContinuousLinearMap L =
      lowerValueCLM.compContinuousAlternatingMap
        ((extDerivWithin (complexCoordinate x d n hn k A p) U z).compContinuousLinearMap L)
    rw [lower_coordinate,he]
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  have hG : ∀ (g : Multiplicative (ZMod n)) (p : ActualCapInterior x d n hn),
      capProductGammaRawPullback x d n hn k g (capLowerRawEmbedding x d n hn k A) p =
        capLowerRawEmbedding x d n hn k (complexGammaRaw x d n hn k g A) p := by
    intro g p
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  have hJ : ∀ (p : ActualCapInterior x d n hn) (v : Fin k → TangentSpace 𝓘(ℝ,E4) p),
      signedRootJ (capLowerRawEmbedding x d n hn k A p v) =
        capLowerRawEmbedding x d n hn k (fun q => Complex.I • A q) p v := by
    intro p v
    change signedRootJ (lowerNative (A p v)) = lowerNative (Complex.I * A p v)
    exact signedRootJ_lowerNative (A p v)
  exact ⟨hS,hD,hG,hJ⟩

end KnotHolonomy.ContractRevision20261114.ActualCapLowerCoefficientEmbedding028
