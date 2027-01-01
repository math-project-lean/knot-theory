import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD07

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
open PD07Reentry1056 DG01

variable (Y : TopCat.{0}) (O : Set Y)

def boundarySupportSubset (K : CompactSupportIndex (TopCat.of O)) :
    Oᶜ ⊆ (imageCompactSupport Y O K).valᶜ :=
  fun _ hb hk => hb (imageCompactSupport_subset Y O K hk)

def boundarySupportPair (K : CompactSupportIndex (TopCat.of O)) :
    TopPair.ofSubset (X := Y) Oᶜ ⟶
      TopPair.ofSubset (X := Y) (imageCompactSupport Y O K).valᶜ :=
  TopPair.ofSubsetMap (𝟙 Y) (boundarySupportSubset Y O K)

def compactBoundaryStage [T2Space Y] (hO : IsOpen O) (q : ℕ)
    (K : CompactSupportIndex (TopCat.of O)) :
    supportCohomology (TopCat.of O) coeff K.val q ⟶
      (TopPair.ofSubset (X := Y) Oᶜ).singularCohomology coeff ℚ coeff q :=
  intrinsicCompactExtension Y O hO K q ≫
    TopPair.singularCohomologyMap (boundarySupportPair Y O K) q

theorem compactBoundaryStage_natural [T2Space Y] (hO : IsOpen O) (q : ℕ)
    (K L : CompactSupportIndex (TopCat.of O)) (h : K ≤ L) :
    supportCohomologyMap coeff q h ≫ compactBoundaryStage Y O hO q L =
      compactBoundaryStage Y O hO q K := by
  unfold compactBoundaryStage
  rw [← Category.assoc, ← intrinsicCompactExtension_natural, Category.assoc]
  congr 1
  unfold supportCohomologyMap
  rw [← TopPair.singularCohomologyMap_comp]
  rfl

def compactBoundaryStageMap [T2Space Y] (hO : IsOpen O) (q : ℕ)
    (K : CompactSupportIndex (TopCat.of O)) :
    SupportStage (TopCat.of O) coeff q K →ₗ[ℚ]
      (TopPair.ofSubset (X := Y) Oᶜ).singularCohomology coeff ℚ coeff q :=
  (compactBoundaryStage Y O hO q K).hom

theorem compactBoundaryStageMap_natural [T2Space Y] (hO : IsOpen O) (q : ℕ)
    (K L : CompactSupportIndex (TopCat.of O)) (h : K ≤ L)
    (a : SupportStage (TopCat.of O) coeff q K) :
    compactBoundaryStageMap Y O hO q L (supportStageMap (TopCat.of O) coeff q K L h a) =
      compactBoundaryStageMap Y O hO q K a :=
  ConcreteCategory.congr_hom (compactBoundaryStage_natural Y O hO q K L h) a

/-- Rational singular cohomology uses the rational dual exactness theorem;
the complex-only SC08 form comparison is not used here. -/
theorem rationalBoundaryRestriction_isIso {X : TopCat.{0}} {B U : Set X} (h : B ⊆ U)
    (e : ContinuousMap.HomotopyEquiv B U) (he : e.toFun = subsetEmbedding h) (q : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff)
      (TopPair.ofSubsetMap (𝟙 X) h) q) := by
  apply RationalCap.relativeCohomologyMap_isIso_of_rationalHomology
  intro k
  let f := TopPair.ofSubsetMap (𝟙 X) h
  have h1 (j : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) coeff j) :=
    absoluteSupportEquiv (ContinuousMap.HomotopyEquiv.refl X) j
  have h2 (j : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) coeff j) := by
    have t := absoluteSupportEquiv e j
    rw [he] at t
    exact t
  exact TopPair.isIso_singularHomologyMap_of_isIso coeff f k (h1 k) (h2 k)
    (fun j _ => h1 j) (fun j _ => h2 j)

theorem compactBoundaryStage_isIso [T2Space Y] (hO : IsOpen O) (q : ℕ)
    (K : CompactSupportIndex (TopCat.of O))
    (e : ContinuousMap.HomotopyEquiv ↥(Oᶜ) ↥((imageCompactSupport Y O K).valᶜ))
    (he : e.toFun = subsetEmbedding (boundarySupportSubset Y O K)) :
    IsIso (compactBoundaryStage Y O hO q K) := by
  haveI := intrinsicRestriction_isIso Y O hO K q
  haveI := rationalBoundaryRestriction_isIso (boundarySupportSubset Y O K) e he q
  unfold compactBoundaryStage intrinsicCompactExtension boundarySupportPair
  infer_instance

theorem rationalBoundaryRestriction_isIso_of_eq {X : TopCat.{0}} {B V U : Set X}
    (h : B ⊆ V) (hVU : V = U) (hBU : B ⊆ U)
    (e : ContinuousMap.HomotopyEquiv B U) (he : e.toFun = subsetEmbedding hBU) (q : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff)
      (TopPair.ofSubsetMap (𝟙 X) h) q) := by
  subst U
  exact rationalBoundaryRestriction_isIso h e he q

theorem compactBoundaryStage_isIso_of_collar [T2Space Y] (hO : IsOpen O) (q : ℕ)
    (K : CompactSupportIndex (TopCat.of O)) {U : Set Y}
    (hKU : (imageCompactSupport Y O K).valᶜ = U) (hBU : Oᶜ ⊆ U)
    (e : ContinuousMap.HomotopyEquiv ↥(Oᶜ) U) (he : e.toFun = subsetEmbedding hBU) :
    IsIso (compactBoundaryStage Y O hO q K) := by
  haveI := intrinsicRestriction_isIso Y O hO K q
  haveI := rationalBoundaryRestriction_isIso_of_eq (boundarySupportSubset Y O K) hKU hBU e he q
  unfold compactBoundaryStage intrinsicCompactExtension boundarySupportPair
  infer_instance

#print axioms compactBoundaryStage_natural
#print axioms compactBoundaryStage_isIso

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
