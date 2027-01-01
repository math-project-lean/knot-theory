import PD071056CommonSupportV3
import PD071056NestedRepresentativeV3
import PD071056OpenDifferenceExtensionsV2
import PD071056GC11LimitReceiverV2
import PD071056PairLimitRepresentative
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Manifold CategoryTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open DG01 GC02 GC03 GC07 PD07Reentry1056

/-- Actual rational compact-support singular cohomology, original pair-excision extensions,
and the signed open MV sequence. Universes and coefficients are the original TopCat.{0}/ℚ.
GC11 is a supplied upstream output, not a newly assumed excision or MV theorem. -/
structure PD07Data : Prop where
  representative (Y : TopCat.{0}) (M : ModuleCat.{0} ℚ) (q : ℕ)
      (z : compactSupportCohomology Y M q) :
      ∃ (K : CompactSupportIndex Y) (x : SupportStage Y M q K), compactSupportOf Y M q K x = z

  zero_witness (Y : TopCat.{0}) (M : ModuleCat.{0} ℚ) (q : ℕ)
      {K : CompactSupportIndex Y} {x : SupportStage Y M q K}
      (h : compactSupportOf Y M q K x = 0) :
      ∃ L : CompactSupportIndex Y, ∃ hKL : K ≤ L, supportStageMap Y M q K L hKL x = 0

  equality_witness (Y : TopCat.{0}) (M : ModuleCat.{0} ℚ) (q : ℕ)
      (K L : CompactSupportIndex Y) (x : SupportStage Y M q K) (y : SupportStage Y M q L) :
      compactSupportOf Y M q K x = compactSupportOf Y M q L y ↔
      ∃ N : CompactSupportIndex Y, ∃ hKN : K ≤ N, ∃ hLN : L ≤ N,
        supportStageMap Y M q K N hKN x = supportStageMap Y M q L N hLN y

  pair_excision {Y : TopCat.{0}} {U W K : Set Y}
      (h : U ⊆ W) (hU : IsOpen U) (hW : IsOpen W) (cK : IsClosed K) (hKU : K ⊆ U) (q : ℕ) :
      IsIso (nestedSupportRestriction h K q)

  extension_representative (Y : TopCat.{0}) [T2Space Y]
      {U W : Set Y} (h : U ⊆ W) (hU : IsOpen U) (hW : IsOpen W)
      (q : ℕ) (K : AmbientSupportIndex Y U)
      (x : (TopPair.interPair U K.val.valᶜ).singularCohomology coeff ℚ coeff q) :
      openSupportExtension Y h hU hW q (nestedLocalRepresentative Y U hU q K x) =
        nestedLocalRepresentative Y W hW q (ambientSupportWeaken h K)
          ((nestedCompactExtension h hU hW K.val.property.isClosed K.property q).hom x)

  extension_id (Y : TopCat.{0}) [T2Space Y] (U : Set Y)
      (hU : IsOpen U) (q : ℕ) (z : OpenCompactH Y U q) :
      openSupportExtension Y (Set.Subset.refl U) hU hU q z = z

  extension_comp (Y : TopCat.{0}) [T2Space Y] {U V W : Set Y}
      (h : U ⊆ V) (j : V ⊆ W) (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
      (q : ℕ) (z : OpenCompactH Y U q) :
      openSupportExtension Y j hV hW q (openSupportExtension Y h hU hV q z) =
        openSupportExtension Y (h.trans j) hU hW q z

  extension_global (Y : TopCat.{0}) [T2Space Y] {U W : Set Y}
      (h : U ⊆ W) (hU : IsOpen U) (hW : IsOpen W) (q : ℕ) (z : OpenCompactH Y U q) :
      compactSupportExtension Y W hW q (openSupportExtension Y h hU hW q z) =
        compactSupportExtension Y U hU q z

  diagonal_components (Y : TopCat.{0}) [T2Space Y]
      (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) (z : OpenCompactH Y (U ∩ V) q) :
      openMVDiagonal Y U V hU hV q z =
        (openSupportExtension Y (show U ∩ V ⊆ U from Set.inter_subset_left) (hU.inter hV) hU q z,
         openSupportExtension Y (show U ∩ V ⊆ V from Set.inter_subset_right) (hU.inter hV) hV q z)

  difference_components (Y : TopCat.{0}) [T2Space Y]
      (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (q : ℕ)
      (z : OpenCompactH Y U q × OpenCompactH Y V q) :
      openMVDifference Y U V hU hV q z =
        openSupportExtension Y (show U ⊆ U ∪ V from Set.subset_union_left) hU (hU.union hV) q z.1 -
        openSupportExtension Y (show V ⊆ U ∪ V from Set.subset_union_right) hV (hU.union hV) q z.2

  middle_kernel (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
      (hU : IsOpen U) (hV : IsOpen V) (q : ℕ)
      (z : OpenCompactH Y U q × OpenCompactH Y V q) (hz : openMVDifference Y U V hU hV q z = 0) :
      ∃ w : OpenCompactH Y (U ∩ V) q, openMVDiagonal Y U V hU hV q w = z

  union_kernel (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
      (hU : IsOpen U) (hV : IsOpen V) (q : ℕ)
      (z : OpenCompactH Y (U ∪ V) q) (hz : openMVBoundary Y U V hU hV q z = 0) :
      ∃ w : OpenCompactH Y U q × OpenCompactH Y V q, openMVDifference Y U V hU hV q w = z

  intersection_kernel (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
      (hU : IsOpen U) (hV : IsOpen V) (q : ℕ)
      (z : OpenCompactH Y (U ∩ V) (q+1)) (hz : openMVDiagonal Y U V hU hV (q+1) z = 0) :
      ∃ w : OpenCompactH Y (U ∪ V) q, openMVBoundary Y U V hU hV q w = z

  degree_zero (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
      (hU : IsOpen U) (hV : IsOpen V)
      (z : OpenCompactH Y (U ∩ V) 0) (hz : openMVDiagonal Y U V hU hV 0 z = 0) : z = 0

  diagonal_difference_zero (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
      (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) (z : OpenCompactH Y (U ∩ V) q) :
      openMVDifference Y U V hU hV q (openMVDiagonal Y U V hU hV q z) = 0

  difference_boundary_zero (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
      (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) (z : OpenCompactH Y U q × OpenCompactH Y V q) :
      openMVBoundary Y U V hU hV q (openMVDifference Y U V hU hV q z) = 0

  boundary_diagonal_zero (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
      (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) (z : OpenCompactH Y (U ∪ V) q) :
      openMVDiagonal Y U V hU hV (q+1) (openMVBoundary Y U V hU hV q z) = 0

  boundary_representative (Y : TopCat.{0}) [T2Space Y] (U V : Set Y) (q : ℕ)
      (p : SupportPairIndex Y U V)
      (x : AmbientDiagramStage Y (U ∪ V) q (supportPairUnion Y U V p)) :
      pairLimitBoundary Y U V q
        (Module.DirectLimit.of ℚ (SupportPairIndex Y U V)
          (fun p => AmbientDiagramStage Y (U ∪ V) q (supportPairUnion Y U V p))
          (pairUnionTransition Y U V q) p x) =
      Module.DirectLimit.of ℚ (SupportPairIndex Y U V)
        (fun p => AmbientDiagramStage Y (U ∩ V) (q+1) (supportPairInter Y U V p))
        (pairInterTransition Y U V (q+1)) p (pairBoundary Y U V q p x)

  original_pair (Z : TopCat.{0}) (A B : Set Z) (hA : IsOpen A) (hB : IsOpen B) :
      PD03Reentry1024.UnionCapCertificate SC20.actual PD01Data.actual PD02Data.actual Z A B hA hB

  original_gc11_refinement {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
     {m : ℕ} (L : E ≃L[ℝ] Coord m)
      (G : FibreTensor (M:=Y) 𝓘(ℝ,E)) (F N collar : Set Y) (height : Y → ℝ)
      (R : Y → E →L[ℝ] E) (sgn : Y → Y → ℝ)
      (H : GC11Data L G F N collar height R sgn)
      (M : ModuleCat.{0} ℚ) (q : ℕ) (K : CompactSupportIndex (TopCat.of Y))
      (O : Set Y) (kF : K.val ⊆ F) (hO : IsOpen O) (kO : K.val ⊆ O)
      (x : SupportStage (TopCat.of Y) M q K) :
      ∃ C : CompactSupportIndex (TopCat.of Y), K.val ⊆ interior C.val ∧ C.val ⊆ O ∧
        ∃ hKC : K ≤ C,
          compactSupportOf (TopCat.of Y) M q C (supportStageMap (TopCat.of Y) M q K C hKC x) =
            compactSupportOf (TopCat.of Y) M q K x

namespace PD07Data

theorem actual : PD07Data where
  representative := compactSupport_representative
  zero_witness := compactSupport_zero_exact
  equality_witness := compactSupport_equality_iff
  pair_excision := nestedSupportRestriction_isIso
  extension_representative := openSupportExtension_local_representative
  extension_id := openSupportExtension_id
  extension_comp := openSupportExtension_comp
  extension_global := originalCompactExtension_nested
  diagonal_components := openMVDiagonal_extensions
  difference_components := openMVDifference_extensions
  middle_kernel := openMV_middle_kernel
  union_kernel := openMV_union_kernel
  intersection_kernel := openMV_inter_kernel
  degree_zero := openMV_zero_kernel
  diagonal_difference_zero := openMV_diagonal_difference
  difference_boundary_zero := openMV_difference_boundary
  boundary_diagonal_zero := openMV_boundary_diagonal
  boundary_representative := pairLimitBoundary_of
  original_pair := original_public
  original_gc11_refinement := original_compact_representative_refinement

end PD07Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
