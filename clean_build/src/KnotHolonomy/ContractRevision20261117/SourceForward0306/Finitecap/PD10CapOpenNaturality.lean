import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD08

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056 PD08Reentry1057

def originalOpenInclusion (Y : TopCat.{0}) {U V : Set Y} (h : U ⊆ V) :
    TopCat.of U ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun z => ⟨z.val,h z.property⟩,continuous_subtype_val.subtype_mk _⟩

theorem original_open_chain_forget (Y : TopCat.{0}) {U V : Set Y} (h : U ⊆ V) :
    qPush (originalOpenInclusion Y h) ≫ qPush (subsetPair Y V).hom =
      qPush (subsetPair Y U).hom := by
  let F := TopCat.toSSet ⋙ (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff
  change F.map (originalOpenInclusion Y h) ≫ F.map (subsetPair Y V).hom =
    F.map (subsetPair Y U).hom
  rw [← F.map_comp]
  rfl

def originalLocalSmallOpenMap (Y : TopCat.{0}) (K : Set Y) {U V : Set Y} (h : U ⊆ V) :
    actualLocalSmallChains Y K U ⟶ actualLocalSmallChains Y K V :=
  SSet.chainComplexMap (unionSmallMap (𝟙 Y)
    (show MapsTo (𝟙 Y) Kᶜ Kᶜ from fun _ hz => hz)
    (show MapsTo (𝟙 Y) U V from fun _ hz => h hz)).left coeff

theorem original_local_small_open_forget (Y : TopCat.{0}) (K : Set Y)
    {U V : Set Y} (h : U ⊆ V) :
    originalLocalSmallOpenMap Y K h ≫
      SSet.chainComplexMap (unionSmallDenominator Y Kᶜ V).ι coeff =
    SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff := by
  let f := unionSmallMap (𝟙 Y)
    (show MapsTo (𝟙 Y) Kᶜ Kᶜ from fun _ hz => hz)
    (show MapsTo (𝟙 Y) U V from fun _ hz => h hz)
  have he : f.left ≫ (unionSmallDenominator Y Kᶜ V).ι =
      (unionSmallDenominator Y Kᶜ U).ι := by
    have hh := f.w
    change f.left ≫ (unionSmallDenominator Y Kᶜ V).ι =
      (unionSmallDenominator Y Kᶜ U).ι ≫ TopCat.toSSet.map (𝟙 Y) at hh
    simpa only [TopCat.toSSet.map_id,Category.comp_id] using hh
  change ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).map f.left ≫
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).map _ = _
  rw [← Functor.map_comp,he]

/-- The same relative cochain and ambient small chain are used before
and after enlarging the open target. -/
theorem original_local_cap_open_chain (Y : TopCat.{0}) (K : Set Y)
    {U V : Set Y} (h : U ⊆ V) (p q : ℕ)
    (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff) :
    (originalLocalSmallOpenMap Y K h).f (p+q) ≫ actualLocalCapMap Y K V p q a =
    actualLocalCapMap Y K U p q a ≫ (qPush (originalOpenInclusion Y h)).f q := by
  have : Mono ((qPush (subsetPair Y V).hom).f q) :=
    (ModuleCat.mono_iff_injective _).mpr (actual_subspace_chain_injective Y V q)
  apply (cancel_mono ((qPush (subsetPair Y V).hom).f q)).mp
  have hf := congrArg (fun F => F.f (p+q)) (original_local_small_open_forget Y K h)
  change (originalLocalSmallOpenMap Y K h).f (p+q) ≫
    (SSet.chainComplexMap (unionSmallDenominator Y Kᶜ V).ι coeff).f (p+q) =
    (SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff).f (p+q) at hf
  have hi := congrArg (fun F => F.f q) (original_open_chain_forget Y h)
  change (qPush (originalOpenInclusion Y h)).f q ≫
    (qPush (subsetPair Y V).hom).f q = (qPush (subsetPair Y U).hom).f q at hi
  rw [Category.assoc,actualLocalCapMap_readback,Category.assoc,hi,
    actualLocalCapMap_readback,←Category.assoc,hf]

theorem original_local_cap_open_homology (Y : TopCat.{0}) (K : Set Y)
    {U V : Set Y} (h : U ⊆ V) (p q : ℕ)
    (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ a = 0) :
    HomologicalComplex.homologyMap (originalLocalSmallOpenMap Y K h) (p+q) ≫
      actualLocalGradedCap Y K V p a ha q =
    actualLocalGradedCap Y K U p a ha q ≫
      HomologicalComplex.homologyMap (qPush (originalOpenInclusion Y h)) q := by
  cases q with
  | zero =>
    change HomologicalComplex.homologyMap _ p ≫ gradedZeroHomologyMap _ _ p _ _ =
      gradedZeroHomologyMap _ _ p _ _ ≫ HomologicalComplex.homologyMap _ 0
    unfold gradedZeroHomologyMap
    simp only [Category.assoc]
    apply shortHomology_natural
    exact original_local_cap_open_chain Y K h p 0 a
  | succ q =>
    change HomologicalComplex.homologyMap _ (p+(q+1)) ≫ gradedPositiveHomologyMap _ _ p _ _ q =
      gradedPositiveHomologyMap _ _ p _ _ q ≫ HomologicalComplex.homologyMap _ (q+1)
    unfold gradedPositiveHomologyMap
    simp only [Category.assoc]
    apply shortHomology_natural
    exact original_local_cap_open_chain Y K h p (q+1) a

/-- The original small-chain comparison is inverted on homology, so
the open-target square holds for the actual ambient fundamental class. -/
theorem original_local_absolute_cap_open (Y : TopCat.{0}) (K : Set Y)
    {U V : Set Y} (h : U ⊆ V) (hK : IsClosed K) (hU : IsOpen U)
    (hV : IsOpen V) (inside : K ⊆ U) (p q : ℕ)
    (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ a = 0) :
    actualLocalAbsoluteGradedCap Y K U hK hU inside p q a ha ≫
      HomologicalComplex.homologyMap (qPush (originalOpenInclusion Y h)) q =
    actualLocalAbsoluteGradedCap Y K V hK hV (inside.trans h) p q a ha := by
  let F := SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff
  have he : (actualOrdinarySmallIso Y Kᶜ U hK.isOpen_compl hU
      (actual_support_open_cover Y K U inside) (p+q)).hom =
      HomologicalComplex.homologyMap F (p+q) :=
    TauCeti.smallSingularHomologyIso_hom coeff _ _ _ _
  have : IsIso (HomologicalComplex.homologyMap F (p+q)) := by rw [←he]; infer_instance
  apply (cancel_epi (HomologicalComplex.homologyMap F (p+q))).mp
  have hf := congrArg (fun f => HomologicalComplex.homologyMap f (p+q))
    (original_local_small_open_forget Y K h)
  rw [HomologicalComplex.homologyMap_comp] at hf
  change _ = HomologicalComplex.homologyMap F (p+q) at hf
  rw [←Category.assoc,actual_local_absolute_graded_small,
    ←hf,Category.assoc,actual_local_absolute_graded_small]
  exact (original_local_cap_open_homology Y K h p q a ha).symm

theorem original_local_support_cap_open (Y : TopCat.{0}) (K : Set Y)
    {U V : Set Y} (h : U ⊆ V) (hK : IsClosed K) (hU : IsOpen U)
    (hV : IsOpen V) (inside : K ⊆ U) (p q : ℕ)
    (a : supportCohomology Y coeff K p) :
    actualLocalGradedSupportClass Y K U hK hU inside p q a ≫
      HomologicalComplex.homologyMap (qPush (originalOpenInclusion Y h)) q =
    actualLocalGradedSupportClass Y K V hK hV (inside.trans h) p q a := by
  obtain ⟨c,hc,hca⟩ := actualCoclass_representatives Y Kᶜ p a
  rw [←hca,actual_local_graded_class_representative,actual_local_graded_class_representative]
  exact original_local_absolute_cap_open Y K h hK hU hV inside p q c hc

/-- Covariance of the original compact-support cap under the exact PD07
extension, on the same support representative and the same ambient class. -/
theorem original_compact_cap_open (Y : TopCat.{0}) [T2Space Y]
    {U V : Set Y} (h : U ⊆ V) (hU : IsOpen U) (hV : IsOpen V) (p q : ℕ)
    (v : (awQChains Y).homology (p+q)) (z : OpenCompactH Y U p) :
    (HomologicalComplex.homologyMap (qPush (originalOpenInclusion Y h)) q).hom
      (actualLocalGradedCompactCap Y U hU p q v z) =
    actualLocalGradedCompactCap Y V hV p q v
      (openSupportExtension Y h hU hV p z) := by
  let : DecidableEq (AmbientSupportIndex Y U) := ambientDiagramIndexDecidableEq Y U
  let E := intrinsicAmbientDiagramEquiv Y U hU p
  obtain ⟨K,a,ha⟩ := Module.DirectLimit.exists_of (E z)
  change ambientDiagramOf Y U p K a = E z at ha
  have hz : z = E.symm (ambientDiagramOf Y U p K a) := by rw [ha,E.symm_apply_apply]
  rw [hz]
  have he : openSupportExtension Y h hU hV p
      (E.symm (ambientDiagramOf Y U p K a)) =
      (intrinsicAmbientDiagramEquiv Y V hV p).symm
        (ambientDiagramOf Y V p (ambientSupportWeaken h K) a) := by
    change (intrinsicAmbientDiagramEquiv Y V hV p).symm
      (ambientOpenInclusion Y h p (E (E.symm _))) = _
    rw [E.apply_symm_apply,ambientOpenInclusion_of]
  rw [he,actual_local_graded_cap_ambient_generator,
    actual_local_graded_cap_ambient_generator]
  exact ConcreteCategory.congr_hom
    (original_local_support_cap_open Y K.val.val h K.val.property.isClosed hU hV K.property p q a) v

#print axioms original_local_cap_open_chain
#print axioms original_local_cap_open_homology
#print axioms original_compact_cap_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
