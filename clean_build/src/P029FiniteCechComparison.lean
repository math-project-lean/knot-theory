import P029TotalChain
import P029SignedLocalComparison
import P029ProductChain
import P029EquivComparison

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029FiniteCech
open SC01 DR01 SC20Actual P029FiniteFiltration
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "L" => P023DR04Labels.Label x d n hn raw
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, AddCommGroup (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, Module ℂ (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, AddCommGroup (localRelative x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (SC01.Filled x d n)) : ∀ q, Module ℂ (localRelative x d n hn V q) := fun _ => inferInstance

/-- Actual graded chain compatibility implies compatibility on the complete
positive product, with the same finite cover and native differentials. -/
theorem absolute_product_chain (a : P029Absolute.Pos x d n hn raw) :
    P029CochainTotal.absoluteProductD x d n hn raw (P029TotalIntegration.absoluteProductMap x d n hn raw a) =
      P029TotalIntegration.absoluteProductMap x d n hn raw (P029Absolute.positiveD x d n hn raw a) := by
  apply P029Homogeneous.chain_of_graded L (P029Absolute.Cells x d n hn raw) (P029CochainTotal.AbsCells x d n hn raw) (fun q s => P029LocalComplex.absolute x d n hn (W x d n hn raw s) q)
    (P029Absolute.positiveD x d n hn raw) (P029CochainTotal.absoluteProductD x d n hn raw)
    (P029Absolute.positiveD_cut x d n hn raw) (P029Homogeneous.differentialFromGraded_cut L (P029CochainTotal.AbsCells x d n hn raw) (P029CochainTotal.absoluteD x d n hn raw))
  intro N z
  simp only [P029CochainTotal.absoluteProductD,P029Absolute.differential,
    P029Homogeneous.differentialFromGraded_gradedD]
  exact P029TotalIntegration.absolute_chain x d n hn raw N z

/-- Finite elimination uses only the fixed local DR03 comparisons and the
literal leading-column rules, never an assumed global de Rham theorem. -/
theorem absolute_cone_exact (r : P029Absolute.Pos x d n hn raw × P029CochainTotal.AbsPos x d n hn raw)
    (hr : P029Homogeneous.coneD L (P029Absolute.Cells x d n hn raw) (P029CochainTotal.AbsCells x d n hn raw) (fun q s => P029LocalComplex.absolute x d n hn (W x d n hn raw s) q)
      (P029Absolute.positiveD x d n hn raw) (P029CochainTotal.absoluteProductD x d n hn raw) r = 0) :
    ∃ z, P029Homogeneous.coneD L (P029Absolute.Cells x d n hn raw) (P029CochainTotal.AbsCells x d n hn raw) (fun q s => P029LocalComplex.absolute x d n hn (W x d n hn raw s) q)
      (P029Absolute.positiveD x d n hn raw) (P029CochainTotal.absoluteProductD x d n hn raw) z = r :=
  P029Homogeneous.cone_exact L (P029Absolute.Cells x d n hn raw) (P029CochainTotal.AbsCells x d n hn raw)
    (P029Absolute.signedLocalD x d n hn raw) (P029CochainTotal.absoluteCellDifferential x d n hn raw)
    (fun q s => P029LocalComplex.absolute x d n hn (W x d n hn raw s) q) (P029Absolute.positiveD x d n hn raw) (P029CochainTotal.absoluteProductD x d n hn raw)
    (P029Absolute.positiveD_leading x d n hn raw) (P029CochainTotal.absoluteProductD_leading x d n hn raw)
    (fun s q a => P029SignedLocal.absolute_chain x d n hn raw s q a)
    (fun s hs => P029SignedLocal.absolute x d n hn raw s hs)
    (P029Absolute.positiveD_square x d n hn raw) (P029CochainTotal.absoluteProductD_square x d n hn raw)
    (absolute_product_chain x d n hn raw) r hr

/-- Full actual homogeneous total comparison, including degree zero,
positive cocycle lifts and kernel primitives. -/
theorem absolute_comparison : ComparisonWitness
    (fun q => P029Absolute.Total x d n hn raw q) (fun q => P029CochainTotal.AbsTotal x d n hn raw q)
    (fun q => (P029Absolute.differential x d n hn raw q).toAddMonoidHom)
    (fun q => (P029CochainTotal.absoluteD x d n hn raw q).toAddMonoidHom)
    (fun q => (P029TotalIntegration.absolute x d n hn raw q).toAddMonoidHom) := by
  have h := P029Homogeneous.comparison_of_cone_exact L (P029Absolute.Cells x d n hn raw) (P029CochainTotal.AbsCells x d n hn raw) (fun q s => P029LocalComplex.absolute x d n hn (W x d n hn raw s) q)
    (P029Absolute.positiveD x d n hn raw) (P029CochainTotal.absoluteProductD x d n hn raw)
    (P029Absolute.positiveD_cut x d n hn raw) (P029Homogeneous.differentialFromGraded_cut L (P029CochainTotal.AbsCells x d n hn raw) (P029CochainTotal.absoluteD x d n hn raw))
    (absolute_cone_exact x d n hn raw)
  simp only [P029CochainTotal.absoluteProductD,P029Absolute.differential,
    P029Homogeneous.differentialFromGraded_gradedD] at h
  exact h

theorem absolute_native_chain (q : ℕ) (a : P029Absolute.Total x d n hn raw q) :
    P029Augmentation.differential (P029AD05Dual.absoluteTotal x d n hn raw) q
      (P029TotalIntegration.absoluteIntegral x d n hn raw q a) =
    P029TotalIntegration.absoluteIntegral x d n hn raw (q+1) (P029Absolute.differential x d n hn raw q a) := by
  change _ = P029CochainTotal.absoluteEquiv x d n hn raw (q+1)
    (P029TotalIntegration.absolute x d n hn raw (q+1) (P029Absolute.differential x d n hn raw q a))
  rw [← P029TotalIntegration.absolute_chain]
  exact (P029CochainTotal.absoluteD_readback x d n hn raw q
    (P029TotalIntegration.absolute x d n hn raw q a)).symm

/-- Coordinate comparison is composed with the genuine finite Čech
comparison to reach the unchanged AD05 native total cochains. -/
theorem absolute_native_comparison : ComparisonWitness
    (fun q => P029Absolute.Total x d n hn raw q)
    (fun q => (P029AD05Dual.absoluteTotal x d n hn raw).X q ⟶ complexCoeff)
    (fun q => (P029Absolute.differential x d n hn raw q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (P029AD05Dual.absoluteTotal x d n hn raw) q).toAddMonoidHom)
    (fun q => (P029TotalIntegration.absoluteIntegral x d n hn raw q).toAddMonoidHom) := by
  apply comparison_comp
    (fun q => P029Absolute.Total x d n hn raw q)
    (fun q => P029CochainTotal.AbsTotal x d n hn raw q)
    (fun q => (P029AD05Dual.absoluteTotal x d n hn raw).X q ⟶ complexCoeff)
    (fun q => (P029Absolute.differential x d n hn raw q).toAddMonoidHom)
    (fun q => (P029CochainTotal.absoluteD x d n hn raw q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (P029AD05Dual.absoluteTotal x d n hn raw) q).toAddMonoidHom)
    (fun q => (P029TotalIntegration.absolute x d n hn raw q).toAddMonoidHom)
    (fun q => (P029CochainTotal.absoluteEquiv x d n hn raw q).toLinearMap.toAddMonoidHom)
    (P029TotalIntegration.absolute_chain x d n hn raw)
    (fun q a => (P029CochainTotal.absoluteD_readback x d n hn raw q a).symm)
    (absolute_comparison x d n hn raw)
  exact comparison_of_equiv
    (fun q => P029CochainTotal.AbsTotal x d n hn raw q)
    (fun q => (P029AD05Dual.absoluteTotal x d n hn raw).X q ⟶ complexCoeff)
    (fun q => (P029CochainTotal.absoluteD x d n hn raw q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (P029AD05Dual.absoluteTotal x d n hn raw) q).toAddMonoidHom)
    (fun q => (P029CochainTotal.absoluteEquiv x d n hn raw q).toAddEquiv)
    (fun q a => (P029CochainTotal.absoluteD_readback x d n hn raw q a).symm)

/-- Actual graded chain compatibility implies compatibility on the complete
positive product, with the same finite cover and native differentials. -/
theorem relative_product_chain (a : P029RelativeCoordinates.Positive x d n hn raw) :
    P029CochainTotal.relativeProductD x d n hn raw (P029TotalIntegration.relativeProductMap x d n hn raw a) =
      P029TotalIntegration.relativeProductMap x d n hn raw (P029RelativeCoordinates.productD x d n hn raw a) := by
  apply P029Homogeneous.chain_of_graded L (P029RelativeCoordinates.Cells x d n hn raw) (P029CochainTotal.RelCells x d n hn raw) (fun q s => P029LocalComplex.relative x d n hn (W x d n hn raw s) q)
    (P029RelativeCoordinates.productD x d n hn raw) (P029CochainTotal.relativeProductD x d n hn raw)
    (P029RelativeFiltration.productD_cut x d n hn raw) (P029Homogeneous.differentialFromGraded_cut L (P029CochainTotal.RelCells x d n hn raw) (P029CochainTotal.relativeD x d n hn raw))
  intro N z
  simp only [P029CochainTotal.relativeProductD,P029RelativeCoordinates.productD,
    P029Homogeneous.differentialFromGraded_gradedD]
  exact P029TotalIntegration.relative_chain x d n hn raw N z

/-- Finite elimination uses only the fixed local DR03 comparisons and the
literal leading-column rules, never an assumed global de Rham theorem. -/
theorem relative_cone_exact (r : P029RelativeCoordinates.Positive x d n hn raw × P029CochainTotal.RelPos x d n hn raw)
    (hr : P029Homogeneous.coneD L (P029RelativeCoordinates.Cells x d n hn raw) (P029CochainTotal.RelCells x d n hn raw) (fun q s => P029LocalComplex.relative x d n hn (W x d n hn raw s) q)
      (P029RelativeCoordinates.productD x d n hn raw) (P029CochainTotal.relativeProductD x d n hn raw) r = 0) :
    ∃ z, P029Homogeneous.coneD L (P029RelativeCoordinates.Cells x d n hn raw) (P029CochainTotal.RelCells x d n hn raw) (fun q s => P029LocalComplex.relative x d n hn (W x d n hn raw s) q)
      (P029RelativeCoordinates.productD x d n hn raw) (P029CochainTotal.relativeProductD x d n hn raw) z = r :=
  P029Homogeneous.cone_exact L (P029RelativeCoordinates.Cells x d n hn raw) (P029CochainTotal.RelCells x d n hn raw)
    (P029RelativeFiltration.signedLocalD x d n hn raw) (P029CochainTotal.relativeCellDifferential x d n hn raw)
    (fun q s => P029LocalComplex.relative x d n hn (W x d n hn raw s) q) (P029RelativeCoordinates.productD x d n hn raw) (P029CochainTotal.relativeProductD x d n hn raw)
    (P029RelativeFiltration.productD_leading x d n hn raw) (P029CochainTotal.relativeProductD_leading x d n hn raw)
    (fun s q a => P029SignedLocal.relative_chain x d n hn raw s q a)
    (fun s hs => P029SignedLocal.relative x d n hn raw s hs)
    (P029RelativeCoordinates.productD_square x d n hn raw) (P029CochainTotal.relativeProductD_square x d n hn raw)
    (relative_product_chain x d n hn raw) r hr

/-- Full actual homogeneous total comparison, including degree zero,
positive cocycle lifts and kernel primitives. -/
theorem relative_comparison : ComparisonWitness
    (fun q => P029RelativeCoordinates.Total x d n hn raw q) (fun q => P029CochainTotal.RelTotal x d n hn raw q)
    (fun q => (P029RelativeCoordinates.differential x d n hn raw q).toAddMonoidHom)
    (fun q => (P029CochainTotal.relativeD x d n hn raw q).toAddMonoidHom)
    (fun q => (P029TotalIntegration.relative x d n hn raw q).toAddMonoidHom) := by
  have h := P029Homogeneous.comparison_of_cone_exact L (P029RelativeCoordinates.Cells x d n hn raw) (P029CochainTotal.RelCells x d n hn raw) (fun q s => P029LocalComplex.relative x d n hn (W x d n hn raw s) q)
    (P029RelativeCoordinates.productD x d n hn raw) (P029CochainTotal.relativeProductD x d n hn raw)
    (P029RelativeFiltration.productD_cut x d n hn raw) (P029Homogeneous.differentialFromGraded_cut L (P029CochainTotal.RelCells x d n hn raw) (P029CochainTotal.relativeD x d n hn raw))
    (relative_cone_exact x d n hn raw)
  simp only [P029CochainTotal.relativeProductD,P029RelativeCoordinates.productD,
    P029Homogeneous.differentialFromGraded_gradedD] at h
  exact h

theorem relative_native_chain (q : ℕ) (a : P029RelativeCoordinates.Total x d n hn raw q) :
    P029Augmentation.differential (P029AD05Dual.relativeTotal x d n hn raw) q
      (P029TotalIntegration.relativeIntegral x d n hn raw q a) =
    P029TotalIntegration.relativeIntegral x d n hn raw (q+1) (P029RelativeCoordinates.differential x d n hn raw q a) := by
  change _ = P029CochainTotal.relativeEquiv x d n hn raw (q+1)
    (P029TotalIntegration.relative x d n hn raw (q+1) (P029RelativeCoordinates.differential x d n hn raw q a))
  rw [← P029TotalIntegration.relative_chain]
  exact (P029CochainTotal.relativeD_readback x d n hn raw q
    (P029TotalIntegration.relative x d n hn raw q a)).symm

/-- Coordinate comparison is composed with the genuine finite Čech
comparison to reach the unchanged AD05 native total cochains. -/
theorem relative_native_comparison : ComparisonWitness
    (fun q => P029RelativeCoordinates.Total x d n hn raw q)
    (fun q => (P029AD05Dual.relativeTotal x d n hn raw).X q ⟶ complexCoeff)
    (fun q => (P029RelativeCoordinates.differential x d n hn raw q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (P029AD05Dual.relativeTotal x d n hn raw) q).toAddMonoidHom)
    (fun q => (P029TotalIntegration.relativeIntegral x d n hn raw q).toAddMonoidHom) := by
  apply comparison_comp
    (fun q => P029RelativeCoordinates.Total x d n hn raw q)
    (fun q => P029CochainTotal.RelTotal x d n hn raw q)
    (fun q => (P029AD05Dual.relativeTotal x d n hn raw).X q ⟶ complexCoeff)
    (fun q => (P029RelativeCoordinates.differential x d n hn raw q).toAddMonoidHom)
    (fun q => (P029CochainTotal.relativeD x d n hn raw q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (P029AD05Dual.relativeTotal x d n hn raw) q).toAddMonoidHom)
    (fun q => (P029TotalIntegration.relative x d n hn raw q).toAddMonoidHom)
    (fun q => (P029CochainTotal.relativeEquiv x d n hn raw q).toLinearMap.toAddMonoidHom)
    (P029TotalIntegration.relative_chain x d n hn raw)
    (fun q a => (P029CochainTotal.relativeD_readback x d n hn raw q a).symm)
    (relative_comparison x d n hn raw)
  exact comparison_of_equiv
    (fun q => P029CochainTotal.RelTotal x d n hn raw q)
    (fun q => (P029AD05Dual.relativeTotal x d n hn raw).X q ⟶ complexCoeff)
    (fun q => (P029CochainTotal.relativeD x d n hn raw q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (P029AD05Dual.relativeTotal x d n hn raw) q).toAddMonoidHom)
    (fun q => (P029CochainTotal.relativeEquiv x d n hn raw q).toAddEquiv)
    (fun q a => (P029CochainTotal.relativeD_readback x d n hn raw q a).symm)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029FiniteCech
