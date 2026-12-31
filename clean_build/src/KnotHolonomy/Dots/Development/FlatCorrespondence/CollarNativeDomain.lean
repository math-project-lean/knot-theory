import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarInnerDescent
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeSource
import KnotHolonomy.Dots.Development.ReferenceConnection.Cutoff

/-! The genuine open collar source and its native smooth covering, local
right inverses and surjective tangent maps. No tangent identification or
global smooth argument is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Filter Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- The actual open punctured source, with its existing manifold structure. -/
def collarSourceOpen (R : ℝ) : TopologicalSpace.Opens Source :=
  ⟨collarSourceDomain R, collarSourceDomain_isOpen R⟩

/-- The actual inner-collar covering takes values in its true open submanifold. -/
def collarOpenCover (R : ℝ) (hR : 0 < R) (w : CollarLogCoordinates) : collarSourceOpen R :=
  ⟨collarInnerPolar R w, collarInnerPolar_mem hR w⟩

theorem collarOpenCover_contMDiff (R : ℝ) (hR : 0 < R) :
    ContMDiff 𝓘(ℝ, CollarLogCoordinates) sourceModel ∞ (collarOpenCover R hR) := by
  apply (ContMDiff.subtypeVal_comp_iff (collarSourceOpen R) _).mp
  exact collarInnerPolar_contMDiff R

/-- A set-theoretic surjectivity theorem on the actual punctured radius range. -/
theorem collarOpenCover_surjective (R : ℝ) (hR : 0 < R) :
    Function.Surjective (collarOpenCover R hR) := by
  intro x
  refine ⟨collarRadialUnreparam R (collarLogLift x.val), ?_⟩
  apply Subtype.ext
  change collarLogPolar (collarRadialReparam R (collarRadialUnreparam R (collarLogLift x.val))) = x.val
  rw [collarRadialReparam_unreparam (collarLogLift_mem_domain x.property.1 x.property.2)]
  exact collarLogLift_projects x.val x.property.1

/-- The actual smooth local branch, with its center chosen in the full cover. -/
def collarOpenLocalLift (R : ℝ) (w : CollarLogCoordinates) (x : collarSourceOpen R) : CollarLogCoordinates :=
  collarRadialUnreparam R (collarLogLocalLift (collarRadialReparam R w) x.val)

theorem collarOpenLocalLift_projects (R : ℝ) (hR : 0 < R) (w : CollarLogCoordinates)
    (x : collarSourceOpen R) :
    collarOpenCover R hR (collarOpenLocalLift R w x) = x := by
  have hd : collarLogLocalLift (collarRadialReparam R w) x.val ∈ collarLogDomain R :=
    ⟨mem_univ _, Real.log_lt_log (norm_pos_iff.mpr x.property.1) x.property.2, mem_univ _⟩
  apply Subtype.ext
  change collarLogPolar (collarRadialReparam R
    (collarRadialUnreparam R (collarLogLocalLift (collarRadialReparam R w) x.val))) = x.val
  rw [collarRadialReparam_unreparam hd]
  exact collarLogLocalLift_projects _ x.val x.property.1

@[simp] theorem collarOpenLocalLift_center (R : ℝ) (hR : 0 < R) (w : CollarLogCoordinates) :
    collarOpenLocalLift R w (collarOpenCover R hR w) = w := by
  change collarRadialUnreparam R
    (collarLogLocalLift (collarRadialReparam R w) (collarLogPolar (collarRadialReparam R w))) = w
  rw [collarLogLocalLift_center, collarRadialUnreparam_reparam]

theorem collarOpenLocalLift_contMDiffAt (R : ℝ) (hR : 0 < R) (w : CollarLogCoordinates) :
    ContMDiffAt sourceModel 𝓘(ℝ, CollarLogCoordinates) ∞
      (collarOpenLocalLift R w) (collarOpenCover R hR w) := by
  have hl := (collarLogLocalLift_contMDiffAt (collarRadialReparam R w)).comp
    (f := fun x : collarSourceOpen R => x.val) (collarOpenCover R hR w) contMDiff_subtype_val.contMDiffAt
  have hu : ContDiffAt ℝ ∞ (collarRadialUnreparam R)
      (collarLogLocalLift (collarRadialReparam R w) (collarOpenCover R hR w).val) := by
    change ContDiffAt ℝ ∞ (collarRadialUnreparam R)
      (collarLogLocalLift (collarRadialReparam R w) (collarLogPolar (collarRadialReparam R w)))
    rw [collarLogLocalLift_center]
    exact ((collarRadialUnreparam_contDiffOn R) _ (collarRadialReparam_mem R w)).contDiffAt
      ((collarLogDomain_isOpen R).mem_nhds (collarRadialReparam_mem R w))
  exact hu.contMDiffAt.comp (collarOpenCover R hR w) hl

/-- Every actual native source tangent lifts through the genuine covering;
this follows by differentiating its true smooth local right inverse. -/
theorem collarOpenCover_mfderiv_surjective (R : ℝ) (hR : 0 < R) (w : CollarLogCoordinates) :
    Function.Surjective (mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel (collarOpenCover R hR) w) := by
  let x := collarOpenCover R hR w
  have he : collarOpenCover R hR ∘ collarOpenLocalLift R w = id :=
    funext (collarOpenLocalLift_projects R hR w)
  have hL := (collarOpenLocalLift_contMDiffAt R hR w).mdifferentiableAt (by simp)
  have hP := (collarOpenCover_contMDiff R hR (collarOpenLocalLift R w x)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp x hP hL
  rw [he, mfderiv_id, collarOpenLocalLift_center] at hd
  intro u
  refine ⟨mfderiv sourceModel 𝓘(ℝ, CollarLogCoordinates) (collarOpenLocalLift R w) x u, ?_⟩
  exact (congrArg (fun L => L u) hd).symm

/-- The genuine inclusion into the existing punctured tube source. -/
def collarTubeInclusion (K : Representative) (x : collarSourceOpen (innerRadius K)) : nativeTubeSourceOpen K :=
  ⟨x.val, ⟨x.property.2.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)), x.property.1⟩⟩

theorem collarTubeInclusion_contMDiff (K : Representative) :
    ContMDiff sourceModel sourceModel ∞ (collarTubeInclusion K) := by
  apply (ContMDiff.subtypeVal_comp_iff (nativeTubeSourceOpen K) _).mp
  exact contMDiff_subtype_val

/-- The actual collar restriction map into Complement K. -/
def collarTubeMap (K : Representative) : collarSourceOpen (innerRadius K) → Complement K :=
  nativeTubeParam K ∘ collarTubeInclusion K

theorem collarTubeMap_contMDiff (K : Representative) :
    ContMDiff sourceModel (𝓡 3) ∞ (collarTubeMap K) :=
  (nativeTubeParam_contMDiff K).comp (collarTubeInclusion_contMDiff K)

/-- The actual base circle projection, with no arclength reparametrization. -/
def collarClock (R : ℝ) (x : collarSourceOpen R) : Circle := x.val.1

theorem collarClock_contMDiff (R : ℝ) :
    ContMDiff sourceModel (𝓡 1) ∞ (collarClock R) :=
  contMDiff_fst.comp contMDiff_subtype_val

/-- Fix the actual normal point represented by radial and angular coordinates zero. -/
def collarBaseSection (R : ℝ) (hR : 0 < R) (s : Circle) : collarSourceOpen R :=
  ⟨(s, (collarInnerPolar R 0).2), collarInnerPolar_mem hR 0⟩

theorem collarBaseSection_contMDiff (R : ℝ) (hR : 0 < R) :
    ContMDiff (𝓡 1) sourceModel ∞ (collarBaseSection R hR) := by
  apply (ContMDiff.subtypeVal_comp_iff (collarSourceOpen R) _).mp
  exact contMDiff_id.prodMk contMDiff_const

@[simp] theorem collarClock_baseSection (R : ℝ) (hR : 0 < R) (s : Circle) :
    collarClock R (collarBaseSection R hR s) = s := rfl

/-- The base retraction is a genuine native smooth map of the actual open collar. -/
def collarBaseRetraction (R : ℝ) (hR : 0 < R) : collarSourceOpen R → collarSourceOpen R :=
  collarBaseSection R hR ∘ collarClock R

theorem collarBaseRetraction_contMDiff (R : ℝ) (hR : 0 < R) :
    ContMDiff sourceModel sourceModel ∞ (collarBaseRetraction R hR) :=
  (collarBaseSection_contMDiff R hR).comp (collarClock_contMDiff R)

/-- The actual base retraction agrees with the literal cover-coordinate retraction. -/
theorem collarBaseRetraction_cover (R : ℝ) (hR : 0 < R) (w : CollarLogCoordinates) :
    collarBaseRetraction R hR (collarOpenCover R hR w) = collarOpenCover R hR (w.1, (0, 0)) := rfl

end KnotHolonomy.Dots.Development.FlatCorrespondence
