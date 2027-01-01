import PointGap
noncomputable section
namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeInvariantSmoothing NativePositiveWeights P036OriginalTargetDensity
open P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open Filter Set
open scoped BigOperators ContDiff Topology RealInnerProductSpace InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1820000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 10300
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
universe u v w s
variable (D : OriginalNativeAnalyticChannel.{u,v})
    (S : OriginalNativeAnalyticChannel.{w,s})
    (i : D.atlas.Chart) (x : D.atlas.Model) (j : S.atlas.Chart) (y : S.atlas.Model)
    (L : D.atlas.Model ≃L[ℝ] S.atlas.Model) (J : S.colour j ≃ₗᵢ[ℝ] D.colour i)
local notation "eD" => Geometry.GG37.nativeMetricFrame D.atlas D.metric i x
local notation "eS" => Geometry.GG37.nativeMetricFrame S.atlas S.metric j y
local notation "DA" => D.atlas
local notation "SA" => S.atlas
local notation "DW" => coreEquiv (D.ordered 1).toNativeLinearTransport D.weight
local notation "SW" => coreEquiv (S.ordered 1).toNativeLinearTransport S.weight
local notation "i1" => NativeOrdered (DA).dimension 1 (D.colour i)
local notation "j1" => NativeOrdered (SA).dimension 1 (S.colour j)
local notation "ij" => (DA).projection i x
local notation "jy" => (SA).projection j y

private def singletonSlot (d : ℕ) : Fin d ≃ (Fin 1 → Fin d) where
  toFun a := fun _ => a
  invFun b := b 0
  left_inv _ := rfl
  right_inv b := by funext i; exact congrArg b (Subsingleton.elim 0 i)

theorem linear_pair (e : Fin (DA).dimension → (DA).Model)
    (he : ∀ k l, D.metric.tensor i x (e k) (e l) = if k = l then 1 else 0)
    (a : i1) :
    (∑ k, ‖a ![e k]‖ ^ 2) =
      nativeOrderedPairing (V := D.colour) D.metric i x a a := by
  refine Eq.trans ?_ (pairing_in_any_actual_orthonormalFrame (V:=D.colour) D.metric i x e he a a)
  refine Fintype.sum_equiv (singletonSlot (DA).dimension) _ _ ?_
  intro k
  have heq : (fun l : Fin 1 => e (singletonSlot (DA).dimension k l)) = ![e k] := by
    funext l; fin_cases l; rfl
  rw [heq,real_inner_self_eq_norm_sq]

theorem value_copy (hx : x ∈ (DA).domain i) (hy : y ∈ (SA).domain j)
    (e : Fin (SA).dimension ≃ Fin (DA).dimension)
    (hg : ∀ v w, S.metric.tensor j y (L v) (L w) = D.metric.tensor i x v w)
    (a : i1) (b : j1) (ha : ∀ v, a ![v] = J (b ![L v])) :
    valueSq D i x a = valueSq S j y b := by
  let f := fun k => L ((eD) (e k))
  have hf (k l : Fin (SA).dimension) :
      S.metric.tensor j y (f k) (f l) = if k=l then 1 else 0 := by
    simp only [f,hg,Geometry.GG37.nativeMetricFrame_orthonormal D.atlas D.metric i x hx,
      EmbeddingLike.apply_eq_iff_eq]
  unfold valueSq
  rw [linear_pair S j y (eS) (Geometry.GG37.nativeMetricFrame_orthonormal S.atlas S.metric j y hy),
      ← linear_pair S j y f hf]
  symm
  exact Fintype.sum_equiv e _ _ (by intro k; rw [ha, LinearIsometryEquiv.norm_map])

#print axioms linear_pair
#print axioms value_copy
end Knot036.Cutoff
end
