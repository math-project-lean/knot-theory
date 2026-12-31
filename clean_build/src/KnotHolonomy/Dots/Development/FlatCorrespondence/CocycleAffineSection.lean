import KnotHolonomy.Dots.Development.FlatCorrespondence.CocycleExtensionBundle
import KnotHolonomy.Dots.Development.FlatCorrespondence.LocalParallelSections
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementPartition

/-!
# Genuine smooth affine sections of the cocycle extension

The actual homogeneous hyperplane is convex. Native local constant sections and
Mathlib's proved smooth partition construction yield a genuine global smooth
section with last coordinate one. No cohomology realization is concluded here.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing
local instance affineSectionSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable {M : Type} [TopologicalSpace M] [LocallyPathConnectedSpace M]
  {ι : Type*} {b : M} (C : SimplyConnectedOpenCover M ι)
  (p : (x : M) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup M b →* SU2) (c : groupCohomology.cocycles₁ (adjointRep ρ))
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- A genuine smooth section of the actual extension bundle exists in the
homogeneous hyperplane t=1, by actual local sections and native smooth convex gluing. -/
theorem exists_cocycleExtensionSmoothSection :
    ∃ σ : ContMDiffSection I (su2 × ℝ) ∞ (cocycleExtensionBundleCore C p ρ c).Fiber,
      ∀ x, (σ x).2 = 1 := by
  apply exists_contMDiffSection_forall_mem_convex_of_local I
    (F_fiber := su2 × ℝ) (cocycleExtensionBundleCore C p ρ c).Fiber
    (fun _ => {z | z.2 = 1})
  · intro x u hu v hv a d ha hd had
    change a * u.2 + d * v.2 = 1
    change u.2 = 1 at hu
    change v.2 = 1 at hv
    rw [hu, hv, mul_one, mul_one, had]
  · intro x
    let i := C.indexAt x
    refine ⟨C.baseSet i, (C.isOpen_baseSet i).mem_nhds (C.mem_baseSet_at x),
      localParallelSection (cocycleExtensionBundleCore C p ρ c) i (0, 1), ?_, ?_⟩
    · intro y hy
      exact (localParallelSection_contMDiffAt I (cocycleExtensionBundleCore C p ρ c)
        i (0, 1) hy).contMDiffWithinAt
    · intro y hy
      rfl

section Complement
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
variable (K : Representative) (base : Complement K)
  (paths : (x : Complement K) → Path.Homotopic.Quotient base x)
  (rep : FundamentalGroup (Complement K) base →* SU2)
  (cocycle : groupCohomology.cocycles₁ (adjointRep rep))
local instance affineComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

/-- All partition/gluing topology assumptions are discharged on the actual
Complement, with its unchanged canonical simply connected cover. -/
theorem exists_complementCocycleSmoothSection :
    ∃ σ : ContMDiffSection (𝓡 3) (su2 × ℝ) ∞
        (cocycleExtensionBundleCore (complementSimplyConnectedOpenCover K) paths rep cocycle).Fiber,
      ∀ x, (σ x).2 = 1 := by
  let : SigmaCompactSpace (Complement K) := complement_sigmaCompact K
  exact exists_cocycleExtensionSmoothSection (complementSimplyConnectedOpenCover K)
    paths rep cocycle (𝓡 3)

end Complement
end KnotHolonomy.Dots.Development.FlatCorrespondence
