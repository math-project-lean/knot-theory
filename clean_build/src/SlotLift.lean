import OutgoingMassRead
import RetainedMassRead
import NeckPieces
import PhysicalSlots
import OutputRoundtrip
import SelectedKeys
import OrdinaryReverse
import CylinderToNativeCap
import CapVanishing
import GlobalTargetBack
import PostedDualRead
import SlotSymbol
import CutBySlots
import RawProjection
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1880000
set_option maxRecDepth 10400
set_option synthInstance.maxHeartbeats 245000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter
open scoped Topology ContDiff BigOperators RealInnerProductSpace InnerProductSpace

namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativePositiveWeights NativeInvariantSmoothing P036OriginalTargetDensity
open P043NativeTensorAlgebra
open P053N12OriginalChannelDifferential P043ChannelMeasureTransport

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (C : LocalConnectionCoefficients A V)
  (g : NativeMetricData A) (H : NativeHodgeTwoData A V) (j : A.Chart) (y : A.Model)
local notation "One" => NativeOrdered A.dimension 1 (V j)
local notation "Two" => NativeOrdered A.dimension 2 (V j)
local notation "eval2" => (Fin 2 → A.Model) → (V j × V j)
local notation "e" => Geometry.GG37.nativeMetricFrame A g j y

variable (D : OriginalNativeAnalyticChannel) (i : D.atlas.Chart) (x : D.atlas.Model)
    (L : D.atlas.Model ≃L[ℝ] A.Model) (J : V j ≃ₗᵢ[ℝ] D.colour i)
local notation "DA" => D.atlas
local notation "eD" => Geometry.GG37.nativeMetricFrame (DA) D.metric i x
local notation "DW" => coreEquiv (D.ordered 1).toNativeLinearTransport D.weight
local notation "i1" => NativeOrdered (DA).dimension 1 (D.colour i)
local notation "ij" => (DA).projection i x

theorem slot_value_copy (hx : x ∈ (DA).domain i) (hy : y ∈ A.domain j)
    (b : Fin A.dimension ≃ Fin (DA).dimension)
    (hg : ∀ a u, g.tensor j y (L a) (L u) = D.metric.tensor i x a u)
    (t : i1) (a : One) (ha : ∀ v, t ![v] = J (a ![L v])) :
    valueSq D i x t = coefficientEnergy (e) a := by
  let f := fun k => L ((eD) (b k))
  have hf (k l : Fin A.dimension) :
      g.tensor j y (f k) (f l) = if k=l then 1 else 0 := by
    simp only [f,hg,Geometry.GG37.nativeMetricFrame_orthonormal D.atlas D.metric i x hx,
      EmbeddingLike.apply_eq_iff_eq]
  let d : Fin A.dimension ≃ (Fin 1 → Fin A.dimension) :=
    ⟨fun a _ => a,fun a => a 0,fun _ => rfl,fun a => by funext k; fin_cases k; rfl⟩
  have hb : coefficientEnergy (e) a = ∑ k, ‖a ![f k]‖ ^ 2 := by
    rw [slot_pair g j y hy, ← pairing_in_any_actual_orthonormalFrame (V:=V) g j y f hf]
    symm
    apply Fintype.sum_equiv d
    intro k
    have he : (fun l : Fin 1 => f (d k l)) = ![f k] := by
      funext l; fin_cases l; rfl
    rw [he,real_inner_self_eq_norm_sq]
  rw [hb]
  symm
  exact Fintype.sum_equiv b _ _ (by intro k; rw [ha,LinearIsometryEquiv.norm_map])

theorem slot_lift
    (BL : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
    (hx : x ∈ (DA).domain i) (hy : y ∈ A.domain j)
    (b : Fin A.dimension ≃ Fin (DA).dimension)
    (hg : ∀ a u, g.tensor j y (L a) (L u) = D.metric.tensor i x a u)
    (hstar : StarCopy D.hodge i x H j y L J)
    (f : D.Base → ℝ) (m : ℝ) (r : D.SourceCore) (t : D.TargetCore)
    (P : Two) (T : eval2) (ξ : A.Model →L[ℝ] ℝ)
    (hd : ∀ v, ξ (L v) = slope D f i x v)
    (hr : ∀ v, ((D.weight.val (ij))⁻¹ •
      orderedCovariantTensor D.connection i (((DW) r).val i) x) v =
      J (P (fun a => L (v a))))
    (ht : ∀ v, ((observe D i x t).1,(observe D i x t).2 v) =
      Prod.map J J (T (fun a => L (v a))))
    (hs : SlotSymbol g H j y (project g H j y P) T ξ m) :
    SymbolAt D (nativeCore D BL r - t) f (ij) m := by
  obtain ⟨a,hs,hm⟩ := hs
  let u : i1 := J.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    (a.compContinuousLinearMap (fun _ => L.toContinuousLinearMap))
  have hu (v : (DA).Model) : u ![v] = J (a ![L v]) := by
    change J (a (fun k => L (![v] k))) = _
    have hh : (fun k : Fin 1 => L (![v] k)) = ![L v] := by funext c; fin_cases c; rfl
    rw [hh]
  refine ⟨i,x,u,hx,rfl,?_,(slot_value_copy g j y D i x L J hx hy b hg u a hu).trans hm⟩
  let Q := (D.weight.val (ij))⁻¹ • orderedCovariantTensor D.connection i (((DW) r).val i) x
  have hp : observe D i x (nativeCore D BL r) = project D.metric D.hodge i x Q :=
    projected D.connection D.metric D.hodge i x D.atlasLaws BL D.reference_smooth
      D.lc_smooth D.actual_first_covariant (D.ordered 0) (D.ordered 1) (D.ordered 2)
      D.alternating2 D.hodgeLaws D.weight r hx
  have hpull := projection_copy D.metric D.hodge i x g H j y L J hx hy b hg hstar Q P (by
    intro v w
    have h : (fun k : Fin 2 => L (![v,w] k)) = ![L v,L w] := by funext k; fin_cases k <;> rfl
    exact (hr ![v,w]).trans (congrArg (fun z => J (P z)) h))
  have hsym := projection_copy D.metric D.hodge i x g H j y L J hx hy b hg hstar
    (firstProduct (slope D f i x) u) (firstProduct ξ a) (by
      intro v w
      have H₀ (z : (DA).Model) (v : (DA).Model) :
          (fun k : Fin 1 => ![z,v] k.succ) = ![v] := by funext k; fin_cases k; rfl
      have H₁ (z : A.Model) (v : A.Model) :
          (fun k : Fin 1 => ![z,v] k.succ) = ![v] := by funext k; fin_cases k; rfl
      rw [firstProduct_apply,firstProduct_apply,H₀,H₁,hu,map_smul]
      exact congrArg (fun a' : ℝ => a' • J (a ![L w])) (hd v).symm)
  change observe D i x (nativeCore D BL r) - observe D i x t =
    project D.metric D.hodge i x (firstProduct (slope D f i x) u)
  rw [hp,hpull,hsym]
  apply Prod.ext
  · let v : Fin 2 → (DA).Model := fun _ => 0
    have h₀ := congrArg Prod.fst (ht v)
    have h₁ := congrArg (fun p => J p.1) (hs (fun k => L (v k)))
    change J (project g H j y P).1 - (observe D i x t).1 = J (sym g H j y ξ a).1
    change (observe D i x t).1 = J (T (fun k => L (v k))).1 at h₀
    rw [h₀,← map_sub]
    exact h₁
  · apply ContinuousAlternatingMap.ext
    intro v
    have h₀ := congrArg Prod.snd (ht v)
    have h₁ := congrArg (fun p => J p.2) (hs (fun k => L (v k)))
    change J ((project g H j y P).2 (fun k => L (v k))) - (observe D i x t).2 v =
      J ((sym g H j y ξ a).2 (fun k => L (v k)))
    change (observe D i x t).2 v = J (T (fun k => L (v k))).2 at h₀
    rw [h₀,← map_sub]
    exact h₁

#print axioms slot_value_copy
#print axioms slot_lift
end Knot036.Cutoff
end
