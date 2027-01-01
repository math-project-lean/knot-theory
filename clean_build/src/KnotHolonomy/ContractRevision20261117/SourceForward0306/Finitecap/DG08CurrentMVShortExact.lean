import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSphereMVPushout
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.Algebra.Homology.HomologySequenceLemmas
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentMVShortExact
open KnotHolonomy.Geometry.SurfaceHomology
open CurrentSphereMVPushout

private abbrev QChains := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficient

private theorem qChainColimit :
    PreservesColimitsOfShape WalkingSpan QChains :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ fun k =>
    inferInstanceAs (PreservesColimitsOfShape WalkingSpan
      ((evaluation SimplexCategoryᵒᵖ Type).obj (Opposite.op ⦋k⦌) ⋙ sigmaConst.obj rationalCoefficient))

private theorem qChainMono {A B : SSet} (a : A ⟶ B) [Mono a] :
    Mono (QChains.map a) :=
  HomologicalComplex.mono_of_mono_f _ fun _ =>
    inferInstanceAs (Mono ((sigmaConst.obj rationalCoefficient).map (a.app _)))

section SignedPushout
variable {C : Type*} [Category* C] [Abelian C]
variable {A B D T : C} {a : A ⟶ B} {b : A ⟶ D} {u : B ⟶ T} {v : D ⟶ T}

def signedPushoutComplex (h : CommSq a b u v) : ShortComplex C where
  f := biprod.lift a (-b)
  g := biprod.desc u v
  zero := by simp [h.w]

private abbrev signedCokernelCofork (q : CommSq a b u v) : CokernelCofork (biprod.lift a (-b)) :=
  CokernelCofork.ofπ (biprod.desc u v) (by simp [q.w])

private def signedPushoutCokernel (q : IsPushout a b u v) :
    IsColimit (signedCokernelCofork q.toCommSq) := by
  let h : IsColimit (PushoutCocone.mk u v q.w) := q.isColimit
  refine Cofork.IsColimit.mk _ (fun s => PushoutCocone.IsColimit.desc h
    (biprod.inl ≫ s.π) (biprod.inr ≫ s.π) ?_) ?_ ?_
  · rw [← sub_eq_zero,← Category.assoc,← Category.assoc,← Preadditive.sub_comp]
    convert! s.condition <;> cat_disch
  · intro s
    dsimp
    ext
    · simp only [biprod.inl_desc_assoc]
      apply PushoutCocone.IsColimit.inl_desc h
    · simp only [biprod.inr_desc_assoc]
      apply PushoutCocone.IsColimit.inr_desc h
  · intro s m hm
    apply PushoutCocone.IsColimit.hom_ext h
    · replace hm := biprod.inl ≫= hm
      dsimp at hm ⊢
      simp only [biprod.inl_desc_assoc] at hm
      rw [hm]
      symm
      apply PushoutCocone.IsColimit.inl_desc h
    · replace hm := biprod.inr ≫= hm
      dsimp at hm ⊢
      simp only [biprod.inr_desc_assoc] at hm
      rw [hm]
      symm
      apply PushoutCocone.IsColimit.inr_desc h

theorem signedPushoutComplex_shortExact (q : IsPushout a b u v) [Mono a] :
    (signedPushoutComplex q.toCommSq).ShortExact where
  exact := (signedPushoutComplex q.toCommSq).exact_of_g_is_cokernel (signedPushoutCokernel q)
  mono_f := mono_of_mono_fac (biprod.lift_fst a (-b))
  epi_g := by
    change Epi (biprod.desc u v)
    rw [Preadditive.epi_iff_cancel_zero]
    intro _ f hf
    exact Cofork.IsColimit.hom_ext (signedPushoutCokernel q) (by simpa [signedCokernelCofork] using hf)
end SignedPushout

/-- The current rational chains of a literal two-set cover, with the
intersection sign (+north,-south). The pushout is the small complex,
not an arbitrarily replaced ambient chain. -/
abbrev currentSmallCoverChainPushout {X : TopCat} (U V : Set X) :=
  letI := qChainColimit
  (currentSmallCoverPushout U V).map QChains

theorem currentSmallCoverChainShortExact {X : TopCat} (U V : Set X) :
    (signedPushoutComplex (currentSmallCoverChainPushout U V).toCommSq).ShortExact := by
  have hm : Mono (TopCat.toSSet.map (TopCat.ofHom
      (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V))))) := inferInstance
  letI : Mono (QChains.map (TopCat.toSSet.map (TopCat.ofHom
      (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))) := qChainMono _
  exact signedPushoutComplex_shortExact (currentSmallCoverChainPushout U V)

#print axioms currentSmallCoverChainShortExact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentMVShortExact
