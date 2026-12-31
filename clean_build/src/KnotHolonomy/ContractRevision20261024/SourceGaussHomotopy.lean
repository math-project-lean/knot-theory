import KnotHolonomy.ContractRevision20261024.SourcePairingContract
import KnotHolonomy.Handoff20261011.IntegralHurewiczGaussParameter
import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereSigns

/-!
Actual homology signs and actual all-loop positive-SOURCE size homotopies.
The torus swap exchanges the literal two triangles of the original B-A cycle;
the sphere antipodal acts by -1 on actual integral H2. Their two signs cancel.
The SOURCE normal-size homotopy is produced from the same geometric separation,
not supplied as an assumption. The remaining positive/negative-side sliding
homotopy is a separate geometric step; no transpose pairing theorem is asserted
until that step is proved.
-/
noncomputable section
open CategoryTheory ContinuousMap Set AlgebraicTopology Convexity
open scoped Topology Manifold ContDiff Simplicial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261024.SourceGaussHomotopy
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Topology.SingularLoopClass
open IntegralSingularLoopClass IntegralTorusGaussCycle IntegralHurewiczSphereSigns
open IntegralHurewiczGaussParameter
open TargetLinkingGaussMap TargetSeifertPairing
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.ProofContracts20261013.Classical
open SourcePairingContract



/- Current-context boundary only; marker is not proof PASS. -/
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceGaussHomotopy.LAST.txt" "SourceGaussHomotopy_DATA_BEGIN_NOT_PASS")
  Lean.logInfo "SourceGaussHomotopy_DATA_BEGIN_NOT_PASS"

def torusSwap : C(Torus, Torus) := ⟨Prod.swap, continuous_swap⟩

theorem torusSwap_simplexA : mappedTorusSimplexA torusSwap = torusSimplexB := rfl
theorem torusSwap_simplexB : mappedTorusSimplexB torusSwap = torusSimplexA := rfl

/-- A literal chain identity, before choosing a homology generator or degree. -/
theorem torusSwap_chain : mappedTorus2ChainZ torusSwap = -torus2ChainZ := by
  rw [mappedTorus2ChainZ_eq_literal, torusSwap_simplexA, torusSwap_simplexB,
    torus2ChainZ]
  abel

theorem torusSwap_cycle : mappedTorus2CycleZ torusSwap = -torus2CycleZ := by
  apply (cancel_mono ((chainComplexZ Torus).iCycles 2)).1
  rw [mappedTorus2CycleZ_iCycles, Preadditive.neg_comp, torus2CycleZ_iCycles,
    torusSwap_chain]

theorem torusSwap_classMap : mappedTorus2ClassMapZ torusSwap = -torus2ClassMapZ := by
  rw [mappedTorus2ClassMapZ, torusSwap_cycle, Preadditive.neg_comp, torus2ClassMapZ]

theorem torusSwap_class :
    ((HnFunctorZ 2).map (TopCat.ofHom torusSwap)).hom torus2ClassZ = -torus2ClassZ := by
  rw [torus2ClassZ_naturality]
  unfold mappedTorus2ClassZ
  rw [torusSwap_classMap]
  rfl

/-- The exact original integer Gauss coordinate negates under swapping its two clocks. -/
theorem gaussCoordinate_precompose_swap (f : C(Torus, Sphere2)) :
    gaussCoordinate (f.comp torusSwap) = -gaussCoordinate f := by
  unfold gaussCoordinate
  have hcomp : TopCat.ofHom (f.comp torusSwap) =
      TopCat.ofHom torusSwap ≫ TopCat.ofHom f := rfl
  rw [hcomp, Functor.map_comp]
  change IntegralHurewiczSphereEquator.sphere2EquatorCoordinatesZ
      (((HnFunctorZ 2).map (TopCat.ofHom f)).hom
        (((HnFunctorZ 2).map (TopCat.ofHom torusSwap)).hom torus2ClassZ)) = _
  rw [torusSwap_class, map_neg, map_neg]

theorem gaussCoordinate_postcompose_antipodal (f : C(Torus, Sphere2)) :
    gaussCoordinate ((sphereAntipodal (E := TargetLinkingGaussMap.E3)).comp f) =
      -gaussCoordinate f := by
  unfold gaussCoordinate
  have hcomp : TopCat.ofHom ((sphereAntipodal (E := TargetLinkingGaussMap.E3)).comp f) =
      TopCat.ofHom f ≫ TopCat.ofHom (sphereAntipodal (E := TargetLinkingGaussMap.E3)) := rfl
  rw [hcomp, Functor.map_comp]
  change IntegralHurewiczSphereEquator.sphere2EquatorCoordinatesZ
      (((HnFunctorZ 2).map (TopCat.ofHom (sphereAntipodal (E := TargetLinkingGaussMap.E3)))).hom
        (((HnFunctorZ 2).map (TopCat.ofHom f)).hom torus2ClassZ)) = _
  rw [sphereAntipodal_H2 (by simp), map_neg]

/-- Both actual orientation reversals cancel, independently of the sphere generator. -/
theorem gaussCoordinate_antipodal_swap (f : C(Torus, Sphere2)) :
    gaussCoordinate ((sphereAntipodal (E := TargetLinkingGaussMap.E3)).comp
      (f.comp torusSwap)) = gaussCoordinate f := by
  rw [gaussCoordinate_postcompose_antipodal, gaussCoordinate_precompose_swap, neg_neg]

theorem gaussCoordinate_homotopy {f g : C(Torus, Sphere2)} (H : f.Homotopy g) :
    gaussCoordinate f = gaussCoordinate g := by
  unfold gaussCoordinate
  rw [Hn_map_eq_of_homotopy 2 H]



/- Current-context boundary only; marker is not proof PASS. -/
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceGaussHomotopy.LAST.txt" "SourceGaussHomotopy_TORUS_DEGREE_DONE_NOT_PASS")
  Lean.logInfo "SourceGaussHomotopy_TORUS_DEGREE_DONE_NOT_PASS"

variable (m : ℕ) (hm : 0 < m)
local instance : ChartedSpace NativeHalfSpace (PositiveCarrier m hm) := positiveChartedSpace m hm
local instance : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm

def sourceParameterDifference
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε δ : ℝ) :
    C(unitInterval × Torus, TargetLinkingGaussMap.E3) where
  toFun z := sourceLoopGaussDifference m hm α β (gaussParameterSegment ε δ z.1) z.2
  continuous_toFun := by
    have ht : Continuous (fun z : unitInterval × Torus => gaussParameterSegment ε δ z.1) :=
      (gaussParameterSegment_continuous ε δ).comp continuous_fst
    have hc : Continuous (fun z : unitInterval × Torus => closedLoopMap α z.2.1) :=
      (closedLoopMap α).continuous.comp (continuous_fst.comp continuous_snd)
    have hn := (rawNormalOffset_joint_contMDiff m hm).continuous.comp (ht.prodMk hc)
    exact (r3ToE3.continuous.comp
      ((positiveInclusion_contMDiff m hm).continuous.comp
        ((closedLoopMap β).continuous.comp (continuous_snd.comp continuous_snd)))).sub
      (r3ToE3.continuous.comp hn)

theorem sourceParameterDifference_ne_zero
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε δ : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (z : unitInterval × Torus) : sourceParameterDifference m hm α β ε δ z ≠ 0 :=
  sourceLoopGaussDifference_ne_zero m hm α β (gaussParameterSegment ε δ z.1)
    (gaussParameterSegment_mem _ ε δ hε hδ z.1) z.2



/- Current-context boundary only; marker is not proof PASS. -/
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceGaussHomotopy.LAST.txt" "SourceGaussHomotopy_PARAMETER_HOMOTOPY_BEGIN_NOT_PASS")
  Lean.logInfo "SourceGaussHomotopy_PARAMETER_HOMOTOPY_BEGIN_NOT_PASS"

/-- Constructed for every original loop pair and every two allowed positive sizes. -/
def sourceParameterHomotopy
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε δ : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) :
    (actualSourcePositiveLoopGaussMap m hm α β ε hε).Homotopy
      (actualSourcePositiveLoopGaussMap m hm α β δ hδ) where
  toContinuousMap := normalizeMap (sourceParameterDifference m hm α β ε δ)
    (sourceParameterDifference_ne_zero m hm α β ε δ hε hδ)
  map_zero_left q := by
    apply Subtype.ext
    change ‖sourceLoopGaussDifference m hm α β (gaussParameterSegment ε δ 0) q‖⁻¹ •
        sourceLoopGaussDifference m hm α β (gaussParameterSegment ε δ 0) q =
      ‖sourceLoopGaussDifference m hm α β ε q‖⁻¹ • sourceLoopGaussDifference m hm α β ε q
    rw [gaussParameterSegment_zero]
  map_one_left q := by
    apply Subtype.ext
    change ‖sourceLoopGaussDifference m hm α β (gaussParameterSegment ε δ 1) q‖⁻¹ •
        sourceLoopGaussDifference m hm α β (gaussParameterSegment ε δ 1) q =
      ‖sourceLoopGaussDifference m hm α β δ q‖⁻¹ • sourceLoopGaussDifference m hm α β δ q
    rw [gaussParameterSegment_one]

/-- Actual all-loop integer degree is independent of the permitted SOURCE size. -/
theorem sourceGaussCoordinate_size_independent
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε δ : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) :
    gaussCoordinate (actualSourcePositiveLoopGaussMap m hm α β ε hε) =
      gaussCoordinate (actualSourcePositiveLoopGaussMap m hm α β δ hδ) :=
  gaussCoordinate_homotopy (sourceParameterHomotopy m hm α β ε δ hε hδ)



/- Private current-context typed Data and whole-RHS readback only.
   Public original Prop contracts and Data values remain unchanged.
   Prop-valued definitions below are not proofs of their defined goals. -/

private def data_torusSwap_type :
    C(Torus, Torus) :=
  @torusSwap

private theorem data_torusSwap_value :
    data_torusSwap_type =
      (⟨Prod.swap, continuous_swap⟩) := rfl

private def data_sourceParameterDifference_type :
    ∀ (m : ℕ) (hm : 0 < m) {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε δ : ℝ),
    C(unitInterval × Torus, TargetLinkingGaussMap.E3) :=
  @sourceParameterDifference

private theorem data_sourceParameterDifference_value :
    data_sourceParameterDifference_type =
      (fun (m : ℕ) (hm : 0 < m) =>
        letI : ChartedSpace NativeHalfSpace (PositiveCarrier m hm) := positiveChartedSpace m hm
        letI : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm
        fun {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε δ : ℝ) =>
          {
            toFun z := sourceLoopGaussDifference m hm α β (gaussParameterSegment ε δ z.1) z.2
            continuous_toFun := by
              have ht : Continuous (fun z : unitInterval × Torus => gaussParameterSegment ε δ z.1) :=
                (gaussParameterSegment_continuous ε δ).comp continuous_fst
              have hc : Continuous (fun z : unitInterval × Torus => closedLoopMap α z.2.1) :=
                (closedLoopMap α).continuous.comp (continuous_fst.comp continuous_snd)
              have hn := (rawNormalOffset_joint_contMDiff m hm).continuous.comp (ht.prodMk hc)
              exact (r3ToE3.continuous.comp
                ((positiveInclusion_contMDiff m hm).continuous.comp
                  ((closedLoopMap β).continuous.comp (continuous_snd.comp continuous_snd)))).sub
                (r3ToE3.continuous.comp hn)
          }) := rfl

private def data_sourceParameterHomotopy_type :
    ∀ (m : ℕ) (hm : 0 < m) {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε δ : ℝ)
        (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
        (hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)),
    (actualSourcePositiveLoopGaussMap m hm α β ε hε).Homotopy
          (actualSourcePositiveLoopGaussMap m hm α β δ hδ) :=
  @sourceParameterHomotopy

private theorem data_sourceParameterHomotopy_value :
    data_sourceParameterHomotopy_type =
      (fun (m : ℕ) (hm : 0 < m) =>
        letI : ChartedSpace NativeHalfSpace (PositiveCarrier m hm) := positiveChartedSpace m hm
        letI : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm
        fun {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε δ : ℝ)
          (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
          (hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) =>
          {
            toContinuousMap := normalizeMap (sourceParameterDifference m hm α β ε δ)
              (sourceParameterDifference_ne_zero m hm α β ε δ hε hδ)
            map_zero_left q := by
              apply Subtype.ext
              change ‖sourceLoopGaussDifference m hm α β (gaussParameterSegment ε δ 0) q‖⁻¹ •
                  sourceLoopGaussDifference m hm α β (gaussParameterSegment ε δ 0) q =
                ‖sourceLoopGaussDifference m hm α β ε q‖⁻¹ • sourceLoopGaussDifference m hm α β ε q
              rw [gaussParameterSegment_zero]
            map_one_left q := by
              apply Subtype.ext
              change ‖sourceLoopGaussDifference m hm α β (gaussParameterSegment ε δ 1) q‖⁻¹ •
                  sourceLoopGaussDifference m hm α β (gaussParameterSegment ε δ 1) q =
                ‖sourceLoopGaussDifference m hm α β δ q‖⁻¹ • sourceLoopGaussDifference m hm α β δ q
              rw [gaussParameterSegment_one]
          }) := rfl


/- Current-context boundary only; marker is not proof PASS. -/
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceGaussHomotopy.LAST.txt" "SourceGaussHomotopy_DATA_READBACKS_DONE_NOT_PASS")
  Lean.logInfo "SourceGaussHomotopy_DATA_READBACKS_DONE_NOT_PASS"



/- Current-context boundary only; marker is not proof PASS. -/
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceGaussHomotopy.LAST.txt" "SourceGaussHomotopy_SOURCE_EOF_NOT_PASS")
  Lean.logInfo "SourceGaussHomotopy_SOURCE_EOF_NOT_PASS"

end KnotHolonomy.ContractRevision20261024.SourceGaussHomotopy
