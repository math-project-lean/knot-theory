import KnotHolonomy.ContractRevision20261020.NativeLocalConnectionRegularity
import KnotHolonomy.ContractRevision20261020.NativeScalarChartDifferential

/-! The original covariant derivative is computed in an actual fixed
bundle frame by its original Leibniz rule and locality. The section, frame,
connection and point are unchanged throughout the finite expansion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (A : CovariantDerivative (𝓡 n) F V)

/-- Finite additivity of the SAME native connection, with differentiability
proved at its actual use site for every section. -/
theorem nativeCovariantDerivative_finsetSum {ι : Type*}
    (sections : ι → (x : M) → V x) (x : M)
    (hsections : ∀ i : ι, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F))
      (fun y => (⟨y, sections i y⟩ : TotalSpace F V)) x)
    (s : Finset ι) :
    A (fun y => ∑ i ∈ s, sections i y) x = ∑ i ∈ s, A (sections i) x := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      change A (0 : (y : M) → V y) x = 0
      exact A.isCovariantDerivativeOnUniv.zero (x := x)
  | insert i s hi ih =>
      have hsum : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F))
          (fun y => (⟨y, ∑ j ∈ s, sections j y⟩ : TotalSpace F V)) x :=
        MDifferentiableAt.sum_section (fun j _ => hsections j)
      have heq : (fun y => ∑ j ∈ insert i s, sections j y) =
          sections i + (fun y => ∑ j ∈ s, sections j y) := by
        funext y
        exact Finset.sum_insert hi
      rw [heq, A.isCovariantDerivativeOnUniv.add (hsections i) hsum,
        ih, Finset.sum_insert hi]

variable {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

/-- Literal fixed-frame scalar coefficient of an original section. -/
def nativeSectionCoefficient (q : M) (s : (x : M) → V x) (i : Fin r) : M → ℝ :=
  fun x => b.repr ((trivializationAt F V q) ⟨x, s x⟩).2 i

/-- The original section is the exact finite sum in the actual native
frame throughout that frame's base set. -/
theorem nativeSection_eq_frame_sum (q : M) (s : (x : M) → V x)
    (x : M) (hx : x ∈ (trivializationAt F V q).baseSet) :
    s x = ∑ i : Fin r, nativeSectionCoefficient F b q s i x • frameSection F b q i x := by
  let e := trivializationAt F V q
  have h := congrArg (e.symmL ℝ x) (b.sum_repr ((e ⟨x, s x⟩).2))
  rw [map_sum] at h
  simp only [map_smul] at h
  symm
  calc
    _ = e.symm x ((e ⟨x, s x⟩).2) := by
      simpa only [e.symmL_apply (R := ℝ) hx,
        nativeSectionCoefficient, frameSection] using h
    _ = s x := (e.continuousLinearEquivAt ℝ x hx).symm_apply_apply (s x)

/-- Smoothness at the actual point passes from the same section to its
literal scalar frame coordinate. -/
theorem nativeSectionCoefficient_contMDiffAt
    (q : M) (s : (x : M) → V x) (x : M)
    (hx : x ∈ (trivializationAt F V q).baseSet)
    (hs : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, s y⟩ : TotalSpace F V)) x) (i : Fin r) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (nativeSectionCoefficient F b q s i) x := by
  letI : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  exact (b.coord i).toContinuousLinearMap.contMDiffAt.comp x
    (((trivializationAt F V q).contMDiffAt_section_iff hx).mp hs)

/-- The exact original connection frame formula as an equality of actual
tangent-to-fiber maps. Its derivative term is the real derivative of the
actual section coefficient, and its connection term uses the original frame. -/
theorem nativeConnection_frame_expansion
    (q : M) (s : (x : M) → V x) (x : M)
    (hx : x ∈ (trivializationAt F V q).baseSet)
    (hs : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, s y⟩ : TotalSpace F V)) x) :
    A s x = ∑ i : Fin r,
      (nativeSectionCoefficient F b q s i x • A (frameSection F b q i) x +
        (mvfderiv (𝓡 n) (nativeSectionCoefficient F b q s i) x).smulRight
          (frameSection F b q i x)) := by
  classical
  let sections : Fin r → (y : M) → V y :=
    fun i y => nativeSectionCoefficient F b q s i y • frameSection F b q i y
  have hframe (i : Fin r) : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, frameSection F b q i y⟩ : TotalSpace F V)) x :=
    ((nativeFrameSection_contMDiffOn F b q i) x hx).contMDiffAt
      ((trivializationAt F V q).open_baseSet.mem_nhds hx)
  have hcoefficient (i : Fin r) := nativeSectionCoefficient_contMDiffAt F b q s x hx hs i
  have hsections (i : Fin r) : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, sections i y⟩ : TotalSpace F V)) x :=
    (hcoefficient i).smul_section (hframe i)
  have hsum : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, ∑ i : Fin r, sections i y⟩ : TotalSpace F V)) x :=
    ContMDiffAt.sum_section (fun i _ => hsections i)
  have heq : ∀ᶠ y in 𝓝 x, s y = ∑ i : Fin r, sections i y := by
    filter_upwards [(trivializationAt F V q).open_baseSet.mem_nhds hx] with y hy
    exact nativeSection_eq_frame_sum F b q s y hy
  have hnative := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hs.mdifferentiableAt (by simp)) (hsum.mdifferentiableAt (by simp)) (by simp) heq
  rw [hnative, nativeCovariantDerivative_finsetSum F A sections x
    (fun i => (hsections i).mdifferentiableAt (by simp))]
  apply Finset.sum_congr rfl
  intro i hi
  exact A.isCovariantDerivativeOnUniv.leibniz
    ((hframe i).mdifferentiableAt (by simp)) ((hcoefficient i).mdifferentiableAt (by simp))

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
