import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02OriginalBidirectionalRegularity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02DiagonalNormalCalibration
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open GC02 GC03 GC04 GC05 GC06 GC07 DG02
variable {m : ℕ} {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    {G : FibreTensor (M:=Y) I} {F M collar : Set Y} {height : Y → ℝ}
variable [IsManifold I ∞ Y]
structure DG02Data (Z : GC07Data I m G F M collar height) where
  W : Set (diagonalWindow Z)
  V : Set (TangentBundle I Y)
  openW : IsOpen W
  openV : IsOpen V
  diagonal : range (diagSection Z) ⊆ W
  zeros : ∀ p : F, (⟨p.val,0⟩ : TangentBundle I Y) ∈ V
  star : ∀ z ∈ V, ∀ t ∈ Icc (0:ℝ) 1, fiberScale (t,z) ∈ V
  pair : W ≃ₜ V
  native_log : ∀ q : W, (pair q).val = chosenWindowPhase Z q.val
  log : Y × Y → TangentBundle I Y
  exp : TangentBundle I Y → Y × Y
  smooth_log : ContMDiffOn (I.prod I) I.tangent ∞ log (Subtype.val '' W)
  smooth_exp : ContMDiffOn I.tangent (I.prod I) ∞ exp V
  log_eq : ∀ q : W, log q.val.val = (pair q).val
  exp_eq : ∀ v : V, exp v.val = (pair.symm v).val.val
  normal : ∀ z : Phase m, normalDifference m (diagonalLinear m z) = z.2
  kernel_eq : (normalDifference m).ker = (LinearMap.id.prod (LinearMap.id : Coord m →ₗ[ℝ] Coord m)).range
  tangent_first : ∀ b : Module.Basis (Fin m) ℝ (Coord m),
    (b.prod b).det (Sum.elim (fun i => (b i,b i)) (fun i => (0,b i))) = 1
namespace DG02
variable [FiniteDimensional ℝ E] [CompactSpace Y] [T2Space Y]
theorem buildDG02 (Z : GC07Data I m G F M collar height)
    (sm : ChartSmoothTensorOn I G univ) (sym : ∀ q u v, G q u v = G q v u) (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
    (hF : IsCompact F) : Nonempty (DG02Data Z) := by
  obtain ⟨W,V,ow,ov,dc,zc,st,L,law⟩ := global_star_exp_pair Z sm sym pos hF
  obtain ⟨log,exp,ls,es,le,ee⟩ := smooth_global_pair_extensions Z sm sym pos ow ov L law
  exact ⟨⟨W,V,ow,ov,dc,zc,st,L,law,log,exp,ls,es,le,ee,normalDifference_expDerivative m,diagonalKer m,tangentFirst_det⟩⟩
#print axioms buildDG02
end DG02
end KnotHolonomy.ContractRevision20261117.SourceForward0306
