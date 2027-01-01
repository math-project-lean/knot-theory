import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11SupportColimit

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
open PD07Reentry1056 DG01

def openInclusion (Y : TopCat.{0}) (O : Set Y) : TopCat.of O ⟶ Y :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

def supportForget (Y : TopCat.{0}) (K : Set Y) (q : ℕ) :
    supportCohomology Y coeff K q ⟶ TopCat.singularCohomology coeff ℚ coeff Y q :=
  (TopPair.ofSubset (X := Y) Kᶜ).singularCohomologyπ coeff ℚ coeff q

theorem supportForget_cast (Y : TopCat.{0}) (S T : Set Y) (h : S = T) (q : ℕ) :
    eqToHom (congrArg (fun K => supportCohomology Y coeff K q) h) ≫
        supportForget Y T q = supportForget Y S q := by
  subst T
  simp

theorem intrinsicSupportCast_forget (Y : TopCat.{0}) (O : Set Y)
    (K : CompactSupportIndex (TopCat.of O)) (q : ℕ) :
    (intrinsicSupportCast Y O K q).hom ≫ supportForget (TopCat.of O) K.val q =
      (TopPair.interPair O (imageCompactSupport Y O K).valᶜ).singularCohomologyπ coeff ℚ coeff q :=
  supportForget_cast (TopCat.of O) _ K.val (imageCompactSupport_preimage Y O K) q

theorem intrinsicRestriction_forget (Y : TopCat.{0}) (O : Set Y)
    (K : CompactSupportIndex (TopCat.of O)) (q : ℕ) :
    intrinsicRestriction Y O K q ≫ supportForget (TopCat.of O) K.val q =
      supportForget Y (imageCompactSupport Y O K).val q ≫
        TopCat.singularCohomologyMap (openInclusion Y O) q := by
  unfold intrinsicRestriction
  rw [Category.assoc,intrinsicSupportCast_forget]
  exact (TopPair.singularCohomologyπ_naturality
    (TopPair.excisionMap O (imageCompactSupport Y O K).valᶜ) q).symm

theorem intrinsicCompactExtension_forget (Y : TopCat.{0}) [T2Space Y]
    (O : Set Y) (hO : IsOpen O) (K : CompactSupportIndex (TopCat.of O)) (q : ℕ) :
    intrinsicCompactExtension Y O hO K q ≫ supportForget Y (imageCompactSupport Y O K).val q ≫
        TopCat.singularCohomologyMap (openInclusion Y O) q =
      supportForget (TopCat.of O) K.val q := by
  rw [← intrinsicRestriction_forget, ← Category.assoc,
    intrinsic_extension_restrict, Category.id_comp]

theorem boundarySupport_forget (Y : TopCat.{0}) (O : Set Y)
    (K : CompactSupportIndex (TopCat.of O)) (q : ℕ) :
    TopPair.singularCohomologyMap (boundarySupportPair Y O K) q ≫
        (TopPair.ofSubset (X := Y) Oᶜ).singularCohomologyπ coeff ℚ coeff q =
      supportForget Y (imageCompactSupport Y O K).val q :=
  TopPair.singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ
    (boundarySupportSubset Y O K) q

theorem compactBoundaryStage_forget (Y : TopCat.{0}) [T2Space Y]
    (O : Set Y) (hO : IsOpen O) (q : ℕ) (K : CompactSupportIndex (TopCat.of O)) :
    compactBoundaryStage Y O hO q K ≫
        (TopPair.ofSubset (X := Y) Oᶜ).singularCohomologyπ coeff ℚ coeff q ≫
        TopCat.singularCohomologyMap (openInclusion Y O) q =
      supportForget (TopCat.of O) K.val q := by
  unfold compactBoundaryStage
  calc
    _ = intrinsicCompactExtension Y O hO K q ≫
        (TopPair.singularCohomologyMap (boundarySupportPair Y O K) q ≫
          (TopPair.ofSubset (X := Y) Oᶜ).singularCohomologyπ coeff ℚ coeff q) ≫
        TopCat.singularCohomologyMap (openInclusion Y O) q := by simp only [Category.assoc]
    _ = _ := by rw [boundarySupport_forget,intrinsicCompactExtension_forget]

theorem supportForget_natural (Y : TopCat.{0}) (q : ℕ)
    (K L : CompactSupportIndex Y) (h : K ≤ L) (a : SupportStage Y coeff q K) :
    (supportForget Y L.val q).hom (supportStageMap Y coeff q K L h a) =
      (supportForget Y K.val q).hom a := by
  have hf : supportCohomologyMap coeff q h ≫ supportForget Y L.val q =
      supportForget Y K.val q :=
    TopPair.singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ
      (R := coeff) (k := ℚ) (M := coeff) (X := Y) (S := K.valᶜ) (S' := L.valᶜ)
      (fun p (hx : p ∉ L.val) (hk : p ∈ K.val) => hx (h hk)) q
  exact ConcreteCategory.congr_hom hf a

/-- The ordinary class of a compact-support class uses the original
relative quotient projection at each stage. -/
def compactSupportForget (Y : TopCat.{0}) (q : ℕ) :
    compactSupportCohomology Y coeff q →ₗ[ℚ] TopCat.singularCohomology coeff ℚ coeff Y q :=
  supportColimitMap Y coeff q (fun K => (supportForget Y K.val q).hom)
    (supportForget_natural Y q)

theorem compactSupportForget_of (Y : TopCat.{0}) (q : ℕ)
    (K : CompactSupportIndex Y) (a : SupportStage Y coeff q K) :
    compactSupportForget Y q (compactSupportOf Y coeff q K a) = (supportForget Y K.val q).hom a := by
  unfold compactSupportForget
  exact supportColimitMap_of Y coeff q
    (V := TopCat.singularCohomology coeff ℚ coeff Y q)
    (fun K => (supportForget Y K.val q).hom) (supportForget_natural Y q) K a

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def originalCompactForget (q : ℕ) := compactSupportForget (TopCat.of (OriginalInterior x d n hn)) q

/-- The literal singular forget-support square for J, the pair quotient,
and the actual interior inclusion. -/
theorem originalCollarExcision_forget (q : ℕ)
    (z : compactSupportCohomology (TopCat.of (OriginalInterior x d n hn)) coeff q) :
    (TopCat.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff)
      (TopCat.ofHom (originalInteriorInclusion x d n hn)) q).hom
      (((actualCapPair x d n hn).singularCohomologyπ coeff ℚ coeff q).hom
        (originalCollarExcision x d n hn q z)) =
      originalCompactForget x d n hn q z := by
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  obtain ⟨K,a,rfl⟩ := PD07Data.actual.representative
    (TopCat.of (OriginalInterior x d n hn)) coeff q z
  rw [originalCollarExcision_stage]
  change _ = compactSupportForget (TopCat.of (OriginalInterior x d n hn)) q
    (compactSupportOf (TopCat.of (OriginalInterior x d n hn)) coeff q K a)
  rw [compactSupportForget_of]
  exact ConcreteCategory.congr_hom
    (compactBoundaryStage_forget (capTop x d n) (capInteriorOpen x d n hn)
      (capInteriorOpen x d n hn).isOpen q K) a

#print axioms intrinsicRestriction_forget
#print axioms compactBoundaryStage_forget
#print axioms originalCollarExcision_forget

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
