import SC24LowerWedgeBase
import SC24NativeTopWedge

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
open Set Manifold CategoryTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC03 SC22 SC22R1 SC22Deck
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

section Native
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H)

def nativeLowerWedge (s : LowerSplit) : SC01.NativeSmooth (M := M) I s.left →
    SC01.NativeSmooth (M := M) I s.right → SC01.NativeSmooth (M := M) I s.degree :=
  match s with
  | .s01 => SC06.nativeScalarWedge I 1
  | .s10 => fun a b => SC06.nativeScalarWedge I 1 b a
  | .s02 => SC06.nativeScalarWedge I 2
  | .s11 => SC10.smoothOneWedge I 1
  | .s20 => fun a b => SC06.nativeScalarWedge I 2 b a
  | .s03 => SC06.nativeScalarWedge I 3
  | .s12 => SC10.smoothOneWedge I 2
  | .s21 => fun a b => SC10.smoothOneWedge I 2 b a
  | .s30 => fun a b => SC06.nativeScalarWedge I 3 b a

theorem nativeLowerWedge_apply (s : LowerSplit)
    (a : SC01.NativeSmooth (M := M) I s.left) (b : SC01.NativeSmooth (M := M) I s.right)
    (y : M) :
    (nativeLowerWedge I s a b).val y = lowerWedge (E := E) s (a.val y) (b.val y) := by
  cases s <;> rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

theorem nativeCoordinate_lowerWedge (s : LowerSplit)
    (a : SC01.NativeSmooth (M := M) I s.left) (b : SC01.NativeSmooth (M := M) I s.right)
    (y : M) (z : E) :
    SC01.nativeCoordinate I s.degree (nativeLowerWedge I s a b).val y z =
      lowerWedge s (SC01.nativeCoordinate I s.left a.val y z)
        (SC01.nativeCoordinate I s.right b.val y z) := by
  cases s
  · exact congrFun (SC10.filled_scalar_coordinate I 1 a b y) z
  · exact congrFun (SC10.filled_scalar_coordinate I 1 b a y) z
  · exact congrFun (SC10.filled_scalar_coordinate I 2 a b y) z
  · exact congrFun (SC10.filled_one_coordinate I 1 a b y) z
  · exact congrFun (SC10.filled_scalar_coordinate I 2 b a y) z
  · exact congrFun (SC10.filled_scalar_coordinate I 3 a b y) z
  · exact congrFun (SC10.filled_one_coordinate I 2 a b y) z
  · exact congrFun (SC10.filled_one_coordinate I 2 b a y) z
  · exact congrFun (SC10.filled_scalar_coordinate I 3 b a y) z

end Native

section Pullback
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N] [FiniteDimensional ℝ E']
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
variable [IsManifold I ∞ M] [IsManifold J ∞ N]
variable {f : N → M} (hf : ContMDiff J I ∞ f)

theorem nativePullback_lowerWedge (s : LowerSplit)
    (a : SC01.NativeSmooth (M := M) I s.left) (b : SC01.NativeSmooth (M := M) I s.right) :
    SC01.nativeSmoothPullback I J hf s.degree (nativeLowerWedge I s a b) =
      nativeLowerWedge J s (SC01.nativeSmoothPullback I J hf s.left a)
        (SC01.nativeSmoothPullback I J hf s.right b) := by
  apply Subtype.ext
  funext y
  rw [nativeLowerWedge_apply]
  change ((nativeLowerWedge I s a b).val (f y)).compContinuousLinearMap
      (mfderiv J I f y) = _
  rw [nativeLowerWedge_apply]
  exact lowerWedge_comp (E := E) (F := E') s _ _ _
end Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem lowerWedge_zero_left (s : LowerSplit) (b : E [⋀^Fin s.right]→L[ℝ] ℂ) :
    lowerWedge s 0 b = 0 := by
  cases s
  · ext v
    change (0 : ℂ) * b v = 0
    simp
  · ext v
    change (b Fin.elim0) * (0 : ℂ) = 0
    simp
  · ext v
    change (0 : ℂ) * b v = 0
    simp
  · ext v
    change SC03.complexWedge₁ 1 (0 : E [⋀^Fin 1]→L[ℝ] ℂ) b v = 0
    rw [SC03.complexWedge₁_apply]
    change (∑ i : Fin 2, (-1 : ℤ)^i.val • (0 * b (i.removeNth v))) = 0
    simp
  · ext v
    change (b Fin.elim0) * (0 : ℂ) = 0
    simp
  · ext v
    change (0 : ℂ) * b v = 0
    simp
  · ext v
    change SC03.complexWedge₁ 2 (0 : E [⋀^Fin 1]→L[ℝ] ℂ) b v = 0
    rw [SC03.complexWedge₁_apply]
    change (∑ i : Fin 3, (-1 : ℤ)^i.val • (0 * b (i.removeNth v))) = 0
    simp
  · ext v
    change SC03.complexWedge₁ 2 b (0 : E [⋀^Fin 2]→L[ℝ] ℂ) v = 0
    rw [SC03.complexWedge₁_apply]
    change (∑ i : Fin 3, (-1 : ℤ)^i.val • (b (fun _ => v i) * 0)) = 0
    simp
  · ext v
    change (b Fin.elim0) * (0 : ℂ) = 0
    simp

theorem lowerWedge_zero_right (s : LowerSplit) (a : E [⋀^Fin s.left]→L[ℝ] ℂ) :
    lowerWedge s a 0 = 0 := by
  cases s
  · ext v
    change (a Fin.elim0) * (0 : ℂ) = 0
    simp
  · ext v
    change (0 : ℂ) * a v = 0
    simp
  · ext v
    change (a Fin.elim0) * (0 : ℂ) = 0
    simp
  · ext v
    change SC03.complexWedge₁ 1 a (0 : E [⋀^Fin 1]→L[ℝ] ℂ) v = 0
    rw [SC03.complexWedge₁_apply]
    change (∑ i : Fin 2, (-1 : ℤ)^i.val • (a (fun _ => v i) * 0)) = 0
    simp
  · ext v
    change (0 : ℂ) * a v = 0
    simp
  · ext v
    change (a Fin.elim0) * (0 : ℂ) = 0
    simp
  · ext v
    change SC03.complexWedge₁ 2 a (0 : E [⋀^Fin 2]→L[ℝ] ℂ) v = 0
    rw [SC03.complexWedge₁_apply]
    change (∑ i : Fin 3, (-1 : ℤ)^i.val • (a (fun _ => v i) * 0)) = 0
    simp
  · ext v
    change SC03.complexWedge₁ 2 (0 : E [⋀^Fin 1]→L[ℝ] ℂ) a v = 0
    rw [SC03.complexWedge₁_apply]
    change (∑ i : Fin 3, (-1 : ℤ)^i.val • (0 * a (i.removeNth v))) = 0
    simp
  · ext v
    change (0 : ℂ) * a v = 0
    simp

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def filledLowerWedge (s : LowerSplit) (a : SC01.OmegaF x d n hn s.left)
    (b : SC01.OmegaF x d n hn s.right) : SC01.OmegaF x d n hn s.degree := by
  letI := capFilledChartedSpace x d n hn
  exact nativeLowerWedge (𝓡∂4) s a b

theorem actualAffineReadback_lowerWedge (m : ℕ) (l : LowerSplit)
    (s : (actualSmoothSingular x d n hn) _⦋m⦌)
    (a : SC01.OmegaF x d n hn l.left) (b : SC01.OmegaF x d n hn l.right)
    (alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin l.left]→L[ℝ] ℂ)
    (beta : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin l.right]→L[ℝ] ℂ)
    (ha : ActualAffineReadback x d n hn m l.left s.val a alpha)
    (hb : ActualAffineReadback x d n hn m l.right s.val b beta) :
    ActualAffineReadback x d n hn m l.degree s.val (filledLowerWedge x d n hn l a b)
      (fun z => lowerWedge l (alpha z) (beta z)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro y U hU f hf hsrc hread z hz hzU
  exact (congrArg₂ (lowerWedge l)
    (ha y U hU f hf hsrc hread z hz hzU)
    (hb y U hU f hf hsrc hread z hz hzU)).trans
      ((lowerWedge_comp l _ _ _).symm.trans
        (congrArg (fun A => A.compContinuousLinearMap (fderiv ℝ f z))
          (nativeCoordinate_lowerWedge (𝓡∂4) l a b y (f z)).symm))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
