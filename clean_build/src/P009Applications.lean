import AD05_T_1059.ActualFillingInjection
import P009HomologyBridge

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial BigOperators Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Applications
open SC20Actual AD01Reentry1013 AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace

variable {Y : Type} [TopologicalSpace Y]

def subsetSingularInclusion (B : Set Y) :
    (Singular (Y:=B)) ⟶ Singular (Y:=Y) :=
  (TopPair.toSSetPair.obj (TopPair.ofSubset (X:=TopCat.of Y) B)).hom

theorem subsetSingularInclusion_apply (B : Set Y) (q : SimplexCategoryᵒᵖ)
    (s : (Singular (Y:=B)).obj q)
    (z : Convexity.StdSimplex ℝ (Fin (q.unop.len+1))) :
    (TopCat.of Y).toSSetObjEquiv q ((subsetSingularInclusion B).app q s) z =
      ((TopCat.of B).toSSetObjEquiv q s z).val := rfl

/-- The original singular subset inclusion has exactly the original support species
    as its image after restriction to K. No boundary quotient is replaced. -/
theorem subset_boundary_species_eq (B : Set Y) (K : (Singular (Y:=Y)).Subcomplex) :
    (K.preimage (subsetSingularInclusion B)).image (subsetSingularInclusion B) =
      supported K B := by
  ext q s
  rw [SSet.Subcomplex.image_obj, SSet.Subcomplex.preimage_obj]
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨ht,?_⟩
    intro z
    rw [subsetSingularInclusion_apply]
    exact ((TopCat.of B).toSSetObjEquiv q t z).property
  · intro hs
    let g := (TopCat.of Y).toSSetObjEquiv q s
    let gb : C(Convexity.StdSimplex ℝ (Fin (q.unop.len+1)), B) :=
      ⟨fun z => ⟨g z,hs.2 z⟩,g.continuous.subtype_mk (fun z => hs.2 z)⟩
    let t := ((TopCat.of B).toSSetObjEquiv q).symm gb
    have ht : (subsetSingularInclusion B).app q t = s := by
      apply ((TopCat.of Y).toSSetObjEquiv q).injective
      ext z
      rw [subsetSingularInclusion_apply]
      change (((TopCat.of B).toSSetObjEquiv q) (((TopCat.of B).toSSetObjEquiv q).symm gb) z).val = _
      rw [Equiv.apply_symm_apply]
      rfl
    refine ⟨t,?_,ht⟩
    change (subsetSingularInclusion B).app q t ∈ K.obj q
    rw [ht]
    exact hs.1

/-- The top species is transported to the original unnormalized ordinary chains. -/
def ordinaryTopChainIso : chains (⊤ : (Singular (Y:=Y)).Subcomplex) ≅
    (Singular (Y:=Y)).chainComplex rationalCoeff :=
  ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).mapIso
    (SSet.Subcomplex.topIso (Singular (Y:=Y)))

theorem ordinary_affine_closed : AffineClosed (⊤ : (Singular (Y:=Y)).Subcomplex) := by
  intro m k s hs v
  trivial

/-- Reuses the accepted AD03 constructor at the actual ordinary top species. -/
theorem ordinarySmallPacket :
    SmallApproximationPacket (⊤ : (Singular (Y:=Y)).Subcomplex) ordinary_affine_closed
      (subdivisionPacket (⊤ : (Singular (Y:=Y)).Subcomplex) ordinary_affine_closed) :=
  smallApproximationPacket _ _ _

section ActualSpecies
variable (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K)
  (P : SubdivisionPacket K hK) (A : SmallApproximationPacket K hK P)
  {m : ℕ} (U : Fin m → Set Y) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
include A hU hcov

/-- The actual AD03 cycle is lifted by the original signed finite total chase. -/
theorem species_cycle_lift (q : ℕ) (c : (chains K).X (q+1))
    (hc : ((chains K).d (q+1) q).hom c = 0) :
    ∃ (N : ℕ) (z : actualTotal K U (q+1)),
      actualTotalCycle K U (q+1) z ∧
      ((smallChainForget K U).f (q+1)).hom (actualTotalE K U (q+1) z) =
        sdIter K hK (q+1) N c ∧
      c - ((smallChainForget K U).f (q+1)).hom (actualTotalE K U (q+1) z) =
        ((chains K).d (q+2) (q+1)).hom (prismIter K hK (q+1) N c) := by
  obtain ⟨N,a,ha,hacy,hprism⟩ := A.cycle U hU hcov q c hc
  have hacy' : ((chains (smallSpecies K U)).d (q+1) (q+1-1)).hom a = 0 := by
    simpa using hacy
  obtain ⟨z,hz,he⟩ := actual_cycle_onto K U (q+1) a hacy'
  refine ⟨N,z,hz,?_,?_⟩
  · rw [he]; exact ha
  · rw [he]; exact hprism

/-- The zero-degree lift retains the original subdivision and prism witness. -/
theorem species_zero_cycle_lift (c : (chains K).X 0) :
    ∃ (N : ℕ) (z : actualTotal K U 0),
      actualTotalCycle K U 0 z ∧
      ((smallChainForget K U).f 0).hom (actualTotalE K U 0 z) = sdIter K hK 0 N c ∧
      c - ((smallChainForget K U).f 0).hom (actualTotalE K U 0 z) =
        ((chains K).d 1 0).hom (prismIter K hK 0 N c) := by
  obtain ⟨N,a,ha,hprism⟩ := A.zero_cycle U hU hcov c
  have hacy : ((chains (smallSpecies K U)).d 0 (0-1)).hom a = 0 := by
    have hd : (chains (smallSpecies K U)).d 0 (0-1) = 0 := by
      apply HomologicalComplex.shape
      simp
    exact ConcreteCategory.congr_hom hd a
  obtain ⟨z,hz,he⟩ := actual_cycle_onto K U 0 a hacy
  refine ⟨N,z,hz,?_,?_⟩
  · rw [he]; exact ha
  · rw [he]; exact hprism

omit A hU hcov in
theorem total_augmentation_cycle (q : ℕ) (z : actualTotal K U (q+1))
    (hz : actualTotalCycle K U (q+1) z) :
    ((chains (smallSpecies K U)).d (q+1) q).hom (actualTotalE K U (q+1) z) = 0 := by
  have hz' : actualTotalD K U q z = 0 := by
    have hz0 : ((actualTotalChain K U).d (q+1) q).hom z = 0 := by
      have heq : q+1-1=q := by omega
      unfold actualTotalCycle at hz
      rw [heq] at hz
      exact hz
    exact (ConcreteCategory.congr_hom (actual_total_chain_d K U q) z).symm.trans hz0
  rw [←actual_total_augmentation_point K U q z,hz']
  exact (actualTotalE K U q).map_zero

/-- An original ambient filling is reflected through AD03, then the same
    small filling is lifted by the finite total augmentation. -/
theorem species_filling_lift (q : ℕ) (z : actualTotal K U (q+1))
    (hz : actualTotalCycle K U (q+1) z) (b : (chains K).X (q+2))
    (hb : ((chains K).d (q+2) (q+1)).hom b =
      ((smallChainForget K U).f (q+1)).hom (actualTotalE K U (q+1) z)) :
    ∃ w : actualTotal K U (q+2), actualTotalD K U (q+1) w = z := by
  obtain ⟨a,ha⟩ := A.filling U hU hcov q (actualTotalE K U (q+1) z)
    (total_augmentation_cycle K U q z hz) b hb
  obtain ⟨w,hw,he⟩ := actual_filling_injection K U (q+1) z hz a ha
  exact ⟨w,hw⟩

theorem species_zero_filling_lift (z : actualTotal K U 0)
    (b : (chains K).X 1)
    (hb : ((chains K).d 1 0).hom b =
      ((smallChainForget K U).f 0).hom (actualTotalE K U 0 z)) :
    ∃ w : actualTotal K U 1, actualTotalD K U 0 w = z := by
  obtain ⟨a,ha⟩ := A.zero_filling U hU hcov (actualTotalE K U 0 z) b hb
  have hz : actualTotalCycle K U 0 z :=
    ConcreteCategory.congr_hom (actual_total_chain_degree_zero K U (0-1)) z
  obtain ⟨w,hw,he⟩ := actual_filling_injection K U 0 z hz a ha
  exact ⟨w,hw⟩
end ActualSpecies

section AllDegrees
variable (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K)
  (P : SubdivisionPacket K hK) (A : SmallApproximationPacket K hK P)
  {m : ℕ} (U : Fin m → Set Y) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)

def speciesFullAugmentation : actualTotalChain K U ⟶ chains K :=
  actualTotalToSmall K U ≫ smallChainForget K U

include A hU hcov in
theorem species_cycle_lift_all (q : ℕ) (c : (chains K).X q)
    (hc : ((chains K).d q (q-1)).hom c = 0) :
    ∃ (N : ℕ) (z : actualTotal K U q),
      actualTotalCycle K U q z ∧
      ((speciesFullAugmentation K U).f q).hom z = sdIter K hK q N c ∧
      c - ((speciesFullAugmentation K U).f q).hom z =
        ((chains K).d (q+1) q).hom (prismIter K hK q N c) := by
  cases q with
  | zero => exact species_zero_cycle_lift K hK P A U hU hcov c
  | succ q =>
    have heq : q+1-1=q := by omega
    rw [heq] at hc
    exact species_cycle_lift K hK P A U hU hcov q c hc

include A hU hcov in
theorem species_filling_lift_all (q : ℕ) (z : actualTotal K U q)
    (hz : actualTotalCycle K U q z) (b : (chains K).X (q+1))
    (hb : ((chains K).d (q+1) q).hom b = ((speciesFullAugmentation K U).f q).hom z) :
    ∃ w : actualTotal K U (q+1), ((actualTotalChain K U).d (q+1) q).hom w = z := by
  cases q with
  | zero =>
    obtain ⟨w,hw⟩ := species_zero_filling_lift K hK P A U hU hcov z b hb
    exact ⟨w,(ConcreteCategory.congr_hom (actual_total_chain_d K U 0) w).trans hw⟩
  | succ q =>
    obtain ⟨w,hw⟩ := species_filling_lift K hK P A U hU hcov q z hz b hb
    exact ⟨w,(ConcreteCategory.congr_hom (actual_total_chain_d K U (q+1)) w).trans hw⟩

include A hU hcov in
theorem species_full_quasiIso : QuasiIso (speciesFullAugmentation K U) := by
  apply P009Bridge.quasiIso_of_cycle_boundary_witnesses
  · intro q c hc
    obtain ⟨N,z,hz,he,hprism⟩ := species_cycle_lift_all K hK P A U hU hcov q c hc
    exact ⟨z,hz,prismIter K hK q N c,hprism⟩
  · intro q z hz b hb
    exact species_filling_lift_all K hK P A U hU hcov q z hz b hb
end AllDegrees

def ordinaryFullAugmentation {m : ℕ} (U : Fin m → Set Y) :
    actualTotalChain (⊤ : (Singular (Y:=Y)).Subcomplex) U ⟶
      (Singular (Y:=Y)).chainComplex rationalCoeff :=
  speciesFullAugmentation (⊤ : (Singular (Y:=Y)).Subcomplex) U ≫ ordinaryTopChainIso.hom

theorem ordinary_full_quasiIso {m : ℕ} (U : Fin m → Set Y)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    QuasiIso (ordinaryFullAugmentation U) := by
  letI : QuasiIso (speciesFullAugmentation (⊤ : (Singular (Y:=Y)).Subcomplex) U) :=
    species_full_quasiIso (⊤ : (Singular (Y:=Y)).Subcomplex) ordinary_affine_closed
      (subdivisionPacket _ ordinary_affine_closed) ordinarySmallPacket U hU hcov
  dsimp only [ordinaryFullAugmentation]
  infer_instance

theorem native_full_quasiIso (A : NativeAtlasData Y) {m : ℕ} (U : Fin m → Set Y)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    QuasiIso (speciesFullAugmentation (nativeSingular A) U) :=
  species_full_quasiIso (nativeSingular A) (native_affine_closed SC20.actual AD01Data.actual A)
    (AD02Data.actual.native A) (AD03Data.actual.native A) U hU hcov

theorem smooth_full_quasiIso
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y]
    {m : ℕ} (U : Fin m → Set Y) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    QuasiIso (speciesFullAugmentation (smoothSingularSubcomplex (Y:=Y) I) U) :=
  species_full_quasiIso (smoothSingularSubcomplex (Y:=Y) I)
    (smooth_affine_closed (Y:=Y) I SC20.actual AD01Data.actual)
    (AD02Data.actual.smooth (Y:=Y) I) (AD03Data.actual.smooth (Y:=Y) I) U hU hcov

theorem filled_smooth_full_quasiIso (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n))
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    QuasiIso (speciesFullAugmentation (filledSmoothSingular x d n hn) U) := by
  letI := capFilledChartedSpace x d n hn
  exact smooth_full_quasiIso (𝓡∂ 4) U hU hcov

/-- The native application consumes exactly the supplied original AD03 proof. -/
theorem native_cycle_lift (A : NativeAtlasData Y) {m : ℕ} (U : Fin m → Set Y)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) (q : ℕ)
    (c : (chains (nativeSingular A)).X q)
    (hc : ((chains (nativeSingular A)).d q (q-1)).hom c = 0) :
    let K := nativeSingular A
    let hK : AffineClosed K := native_affine_closed SC20.actual AD01Data.actual A
    ∃ (N : ℕ) (z : actualTotal K U q), actualTotalCycle K U q z ∧
      ((speciesFullAugmentation K U).f q).hom z = sdIter K hK q N c ∧
      c - ((speciesFullAugmentation K U).f q).hom z =
        ((chains K).d (q+1) q).hom (prismIter K hK q N c) :=
  species_cycle_lift_all (nativeSingular A) (native_affine_closed SC20.actual AD01Data.actual A)
    (AD02Data.actual.native A) (AD03Data.actual.native A) U hU hcov q c hc

theorem native_filling_lift (A : NativeAtlasData Y) {m : ℕ} (U : Fin m → Set Y)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) (q : ℕ)
    (z : actualTotal (nativeSingular A) U q) (hz : actualTotalCycle (nativeSingular A) U q z)
    (b : (chains (nativeSingular A)).X (q+1))
    (hb : ((chains (nativeSingular A)).d (q+1) q).hom b =
      ((speciesFullAugmentation (nativeSingular A) U).f q).hom z) :
    ∃ w : actualTotal (nativeSingular A) U (q+1),
      ((actualTotalChain (nativeSingular A) U).d (q+1) q).hom w = z :=
  species_filling_lift_all (nativeSingular A) (native_affine_closed SC20.actual AD01Data.actual A)
    (AD02Data.actual.native A) (AD03Data.actual.native A) U hU hcov q z hz b hb

/-- The filled-cap application retains the original smooth species and operators. -/
theorem filled_smooth_cycle_lift (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n))
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) (q : ℕ)
    (c : (chains (filledSmoothSingular x d n hn)).X q)
    (hc : ((chains (filledSmoothSingular x d n hn)).d q (q-1)).hom c = 0) :
    letI := capFilledChartedSpace x d n hn
    let K := filledSmoothSingular x d n hn
    let hK : AffineClosed K := smooth_affine_closed (Y:=Filled x d n) (𝓡∂ 4)
      SC20.actual AD01Data.actual
    ∃ (N : ℕ) (z : actualTotal K U q), actualTotalCycle K U q z ∧
      ((speciesFullAugmentation K U).f q).hom z = sdIter K hK q N c ∧
      c - ((speciesFullAugmentation K U).f q).hom z =
        ((chains K).d (q+1) q).hom (prismIter K hK q N c) := by
  letI := capFilledChartedSpace x d n hn
  exact species_cycle_lift_all (filledSmoothSingular x d n hn)
    (smooth_affine_closed (Y:=Filled x d n) (𝓡∂ 4) SC20.actual AD01Data.actual)
    (AD02Data.actual.smooth (Y:=Filled x d n) (𝓡∂ 4))
    (AD03Data.actual.smooth (Y:=Filled x d n) (𝓡∂ 4)) U hU hcov q c hc

theorem filled_smooth_filling_lift (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n))
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) (q : ℕ)
    (z : actualTotal (filledSmoothSingular x d n hn) U q)
    (hz : actualTotalCycle (filledSmoothSingular x d n hn) U q z)
    (b : (chains (filledSmoothSingular x d n hn)).X (q+1))
    (hb : ((chains (filledSmoothSingular x d n hn)).d (q+1) q).hom b =
      ((speciesFullAugmentation (filledSmoothSingular x d n hn) U).f q).hom z) :
    ∃ w : actualTotal (filledSmoothSingular x d n hn) U (q+1),
      ((actualTotalChain (filledSmoothSingular x d n hn) U).d (q+1) q).hom w = z := by
  letI := capFilledChartedSpace x d n hn
  exact species_filling_lift_all (filledSmoothSingular x d n hn)
    (smooth_affine_closed (Y:=Filled x d n) (𝓡∂ 4) SC20.actual AD01Data.actual)
    (AD02Data.actual.smooth (Y:=Filled x d n) (𝓡∂ 4))
    (AD03Data.actual.smooth (Y:=Filled x d n) (𝓡∂ 4)) U hU hcov q z hz b hb

theorem filled_common_depth (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) {m : ℕ} (U : Fin m → Set (Filled x d n))
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    letI := capFilledChartedSpace x d n hn
    let K := filledSmoothSingular x d n hn
    let hK : AffineClosed K := smooth_affine_closed (Y:=Filled x d n) (𝓡∂ 4)
      SC20.actual AD01Data.actual
    ∀ (q : ℕ) (c : (chains K).X (q+1)), ∃ N, ∀ j ≥ N,
      sdIter K hK (q+1) j c ∈ LinearMap.range ((smallChainForget K U).f (q+1)).hom ∧
      sdIter K hK q j (((chains K).d (q+1) q).hom c) ∈
        LinearMap.range ((smallChainForget K U).f q).hom := by
  letI := capFilledChartedSpace x d n hn
  exact (AD03Data.actual.smooth (Y:=Filled x d n) (𝓡∂ 4)).common_boundary U hU hcov

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Applications
