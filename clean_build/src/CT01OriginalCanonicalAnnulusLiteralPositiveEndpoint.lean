import CT01OriginalSourceCanonicalIntegralAnnulus
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set CategoryTheory Manifold DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCanonicalAnnulusLiteralPositiveEndpoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus NativeActualSourceAnnulusPrism
open NativeActualOriginalSourceFundamentalCycle
open CT01OriginalSourceIntegralAnnulusStrip CT01OriginalSourceIntegralAnnulusComparison
open CT01OriginalSourceCanonicalIntegralAnnulus CT01OutgoingSameSeamSupportedChain

variable {K : Representative} (d : ImmersedDisk K)
local notation "M" => PuncturedSource d

theorem canonical_original_integral_annulus_normalized :
    SourceFundamentalCycle d (originalSourceAnnulusTwoChain d) :=
  actualOriginalSourceAnnulusFundamentalCycle d

theorem canonical_original_integral_annulus_boundary :
    (chains M).d 2 1 (originalSourceAnnulusTwoChain d) =
      (push (sourceAnnulusSlice d 0)).f 1 (-originalPositiveCircleChain) +
      (push (sourceAnnulusSlice d 1)).f 1 originalPositiveCircleChain := by
  rw [canonical_original_integral_annulus_literal_strip,originalIntegralAnnulusStrip_boundary d _ originalPositiveCircleChain_cycle]
  change _ = ((push (sourceAnnulusSlice d 0)).f 1).hom (-originalPositiveCircleChain) + _
  rw [map_neg]
  abel

private theorem push_comp {A B Z : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z]
    (f : C(A,B)) (g : C(B,Z)) (n : ℕ) (v : (chains A).X n) :
    (push (g.comp f)).f n v = (push g).f n ((push f).f n v) :=
  ConcreteCategory.congr_hom
    (congrArg (fun k => k.f n) (integralFunctor.map_comp (TopCat.ofHom f) (TopCat.ofHom g))) v

private theorem ends_disjoint :
    Disjoint (range (sourceAnnulusSlice d 0)) (range (sourceAnnulusSlice d 1)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,rfl⟩ ⟨b,h⟩
  have e := congrArg (fun p => (actualSourceAnnulusHomeomorph d p).2) h
  change ((actualSourceAnnulusHomeomorph d) ((actualSourceAnnulusHomeomorph d).symm (b,1))).2 =
    ((actualSourceAnnulusHomeomorph d) ((actualSourceAnnulusHomeomorph d).symm (a,0))).2 at e
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply] at e
  have h01 := congrArg Subtype.val e
  change (1:ℝ) = 0 at h01
  norm_num at h01

private theorem end_supported (s : unitInterval) (v : (chains Circle).X 1) :
    (push (sourceAnnulusSlice d s)).f 1 v ∈ integralSingularChainsIn 1 (range (sourceAnnulusSlice d s)) := by
  let f := sourceAnnulusSlice d s
  let A := range f
  let g : C(Circle,↥A) := ⟨fun θ => ⟨f θ,⟨θ,rfl⟩⟩,f.continuous.subtype_mk _⟩
  let j : C(↥A,M) := singularSubspaceInclusion A
  rw [integralSingularChainsIn_eq_range]
  refine ⟨(push g).f 1 v,?_⟩
  exact (push_comp g j 1 v).symm

private theorem angular_slice_injective (s : unitInterval) :
    Function.Injective ((push (sourceAnnulusSlice d s)).f 1).hom := by
  intro a b hab
  let r := sourceAnnulusAngle d
  let f := sourceAnnulusSlice d s
  have eq : r.comp f = ContinuousMap.id Circle := by
    apply ContinuousMap.ext
    intro θ
    change ((actualSourceAnnulusHomeomorph d) ((actualSourceAnnulusHomeomorph d).symm (θ,s))).1 = θ
    rw [Homeomorph.apply_symm_apply]
  have t := congrArg ((push r).f 1).hom hab
  change (push r).f 1 ((push f).f 1 a) = (push r).f 1 ((push f).f 1 b) at t
  rw [← push_comp,← push_comp, eq] at t
  have h : push (ContinuousMap.id Circle) = 𝟙 (chains Circle) := integralFunctor.map_id _
  rw [h] at t
  exact t

/-- For the SAME canonical original annulus chain, the outgoing angular
chain in EVERY literal two-end split is the actual positive integral
circle loop, not just an unspecified generator or a rational class. -/
theorem canonical_original_angular_subchain_is_positive
    (a b : (chains Circle).X 1)
    (h : (chains M).d 2 1 (originalSourceAnnulusTwoChain d) =
      (push (sourceAnnulusSlice d 0)).f 1 a + (push (sourceAnnulusSlice d 1)).f 1 b) :
    b = originalPositiveCircleChain := by
  let f := sourceAnnulusSlice d 0
  let g := sourceAnnulusSlice d 1
  let U := range f
  let V := range g
  rw [canonical_original_integral_annulus_boundary] at h
  have eq : (push g).f 1 (b-originalPositiveCircleChain) =
      (push f).f 1 (-originalPositiveCircleChain-a) := by
    change ((push g).f 1).hom _ = ((push f).f 1).hom _
    rw [map_sub,map_sub]
    change (push g).f 1 b - (push g).f 1 originalPositiveCircleChain =
      (push f).f 1 (-originalPositiveCircleChain) - (push f).f 1 a
    change (push f).f 1 (-originalPositiveCircleChain) + (push g).f 1 originalPositiveCircleChain =
      (push f).f 1 a + (push g).f 1 b at h
    calc
      _ = ((push f).f 1 a + (push g).f 1 b) -
          ((push f).f 1 a + (push g).f 1 originalPositiveCircleChain) := by abel
      _ = ((push f).f 1 (-originalPositiveCircleChain) + (push g).f 1 originalPositiveCircleChain) -
          ((push f).f 1 a + (push g).f 1 originalPositiveCircleChain) := by rw [←h]
      _ = _ := by abel
  have hU := end_supported d 0 (-originalPositiveCircleChain-a)
  have hV := end_supported d 1 (b-originalPositiveCircleChain)
  rw [← eq] at hU
  have hel : (push g).f 1 (b-originalPositiveCircleChain) ∈
      integralSingularChainsIn 1 U ⊓ integralSingularChainsIn 1 V := ⟨hU,hV⟩
  have hUV : U ∩ V = ∅ := Set.disjoint_iff_inter_eq_empty.mp (ends_disjoint d)
  rw [← integralSingularChainsIn_inter,hUV,integralSingularChainsIn_empty] at hel
  have hzero : (push g).f 1 (b-originalPositiveCircleChain) = 0 := by simpa using hel
  apply sub_eq_zero.mp
  apply angular_slice_injective d 1
  change (push g).f 1 (b-originalPositiveCircleChain) = ((push g).f 1).hom 0
  rw [map_zero,hzero]

#print axioms canonical_original_integral_annulus_normalized
#print axioms canonical_original_integral_annulus_boundary
#print axioms canonical_original_angular_subchain_is_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCanonicalAnnulusLiteralPositiveEndpoint
