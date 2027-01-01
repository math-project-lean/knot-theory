import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02GlobalNativeConnector
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
open GC02 GC03 GC07
variable {m : ℕ} {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    {G : FibreTensor (M:=Y) I} {F M collar : Set Y} {height : Y → ℝ}
variable (Z : GC07Data I m G F M collar height)
def chosenWindowLog (q : diagonalWindow Z) : TangentSpace I q.val.1 :=
    mfderivWithin 𝓘(ℝ,ℝ) I (chosenConnector Z q) (Icc 0 1) 0 1
theorem chosenWindowLog_eq (q : diagonalWindow Z) (i : F) (h0 : q.val.1 ∈ Z.ball i)
    (h1 : q.val.2 ∈ Z.ball i) (c : ℝ → Y) (c0 : c 0 = q.val.1) (c1 : c 1 = q.val.2)
    (cg : NativeGeo (m:=m) I G c) (cm : MapsTo c (Icc 0 1) (Z.ball i)) :
    chosenWindowLog Z q = mfderivWithin 𝓘(ℝ,ℝ) I c (Icc 0 1) 0 1 := by
  have eq := chosenConnector_unique Z q i h0 h1 c c0 c1 cg cm
  have eq0 := eq (show (0:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  unfold chosenWindowLog
  rw [mfderivWithin_congr eq eq0]
  rfl
def chosenWindowPhase (q : diagonalWindow Z) : TangentBundle I Y := ⟨q.val.1,chosenWindowLog Z q⟩
#print axioms chosenWindowLog_eq
#print axioms chosenWindowPhase
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
