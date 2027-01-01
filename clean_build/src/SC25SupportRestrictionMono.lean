import SC25SupportNative

/-! Degreewise injectivity of the literal admissible restriction. The
retraction is a degree map on free simplex generators and is not asserted
to be a chain map or a smoothing operator. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open SC20Actual

def restrictionDegreeValue (P : SSetPair) (K : P.right.Subcomplex) (n : ℕ)
    (s : P.right _⦋n⦌) : rationalCoeff ⟶ ((P.restrict K).chainComplex rationalCoeff).X n := by
  classical
  exact if hs : s ∈ K.obj (Opposite.op ⦋n⦌) then
    K.toSSet.ιChainComplex ⟨s,hs⟩ ≫ ((P.restrict K).chainComplexπ rationalCoeff).f n else 0

def restrictionDegreeProjection (P : SSetPair) (K : P.right.Subcomplex) (n : ℕ) :
    (P.right.chainComplex rationalCoeff).X n ⟶ ((P.restrict K).chainComplex rationalCoeff).X n :=
  Sigma.desc (restrictionDegreeValue P K n)

theorem restrictionDegreeProjection_ι (P : SSetPair) (K : P.right.Subcomplex) (n : ℕ)
    (s : P.right _⦋n⦌) :
    P.right.ιChainComplex s ≫ restrictionDegreeProjection P K n =
      restrictionDegreeValue P K n s := by
  simp [restrictionDegreeProjection,SSet.ιChainComplex]

theorem restrictionDegreeProjection_boundary (P : SSetPair) (K : P.right.Subcomplex) (n : ℕ) :
    (SSet.chainComplexMap P.hom rationalCoeff).f n ≫ restrictionDegreeProjection P K n = 0 := by
  classical
  apply SSet.chainComplex_hom_ext
  intro s
  rw [← Category.assoc,SSet.ι_chainComplexMap_f,comp_zero]
  change P.right.ιChainComplex (P.hom.app _ s) ≫ restrictionDegreeProjection P K n = 0
  rw [restrictionDegreeProjection_ι]
  unfold restrictionDegreeValue
  split_ifs with hs
  · have h := congrArg (fun f => f.f n) ((P.restrict K).chainComplex_condition rationalCoeff)
    change (SSet.chainComplexMap (P.restrict K).hom rationalCoeff).f n ≫
      ((P.restrict K).chainComplexπ rationalCoeff).f n = 0 at h
    have hh := congrArg (fun f => (P.restrict K).left.ιChainComplex ⟨s,hs⟩ ≫ f) h
    rw [← Category.assoc,SSet.ι_chainComplexMap_f,comp_zero] at hh
    exact hh
  · rfl

def restrictionDegreeRetraction (P : SSetPair) (K : P.right.Subcomplex) (n : ℕ) :
    (P.chainComplex rationalCoeff).X n ⟶ ((P.restrict K).chainComplex rationalCoeff).X n :=
  (P.isColimitCokernelCoforkChainComplexX rationalCoeff n).desc
    (CokernelCofork.ofπ (restrictionDegreeProjection P K n)
      (restrictionDegreeProjection_boundary P K n))

theorem restrictionDegreeRetraction_π (P : SSetPair) (K : P.right.Subcomplex) (n : ℕ) :
    (P.chainComplexπ rationalCoeff).f n ≫ restrictionDegreeRetraction P K n =
      restrictionDegreeProjection P K n :=
  (P.isColimitCokernelCoforkChainComplexX rationalCoeff n).fac
    (CokernelCofork.ofπ (restrictionDegreeProjection P K n)
      (restrictionDegreeProjection_boundary P K n)) WalkingParallelPair.one

theorem restrictionDegreeRetraction_left (P : SSetPair) (K : P.right.Subcomplex) (n : ℕ) :
    (SSetPair.chainComplexMap (P.restrictι K) rationalCoeff).f n ≫
      restrictionDegreeRetraction P K n = 𝟙 _ := by
  classical
  apply (cancel_epi (((P.restrict K).chainComplexπ rationalCoeff).f n)).mp
  have h := congrArg (fun f => f.f n)
    (SSetPair.chainComplexπ_naturality rationalCoeff (P.restrictι K))
  change (SSet.chainComplexMap K.ι rationalCoeff).f n ≫ (P.chainComplexπ rationalCoeff).f n =
    ((P.restrict K).chainComplexπ rationalCoeff).f n ≫
      (SSetPair.chainComplexMap (P.restrictι K) rationalCoeff).f n at h
  rw [← Category.assoc,← h,Category.assoc,restrictionDegreeRetraction_π,Category.comp_id]
  apply SSet.chainComplex_hom_ext
  intro s
  rw [← Category.assoc,SSet.ι_chainComplexMap_f,restrictionDegreeProjection_ι]
  change restrictionDegreeValue P K n s.val =
    K.toSSet.ιChainComplex s ≫ ((P.restrict K).chainComplexπ rationalCoeff).f n
  rw [restrictionDegreeValue, dif_pos s.property]
  rfl

theorem restrictionDegree_mono (P : SSetPair) (K : P.right.Subcomplex) (n : ℕ) :
    Mono ((SSetPair.chainComplexMap (P.restrictι K) rationalCoeff).f n) :=
  mono_of_mono_fac (restrictionDegreeRetraction_left P K n)

theorem restrictionDegree_injective (P : SSetPair) (K : P.right.Subcomplex) (n : ℕ) :
    Function.Injective ((SSetPair.chainComplexMap (P.restrictι K) rationalCoeff).f n).hom := by
  letI := restrictionDegree_mono P K n
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
