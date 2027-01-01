import P053DeckConnectionNaturality

/-! The actual metric trace in two different colour spaces, through an
independent tangent equivalence. The only inputs are the original
orthonormal frame and the all-slot first-jet readback identities. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Function
open scoped Topology BigOperators Matrix
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets P038Geometry
namespace P053.CrossMetricTrace
universe u v w
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (g : NativeMetricData A)
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
  (e : Module.Basis (Fin A.dimension) ℝ A.Model)
  (D : A.Model ≃L[ℝ] A.Model) (T : V →L[ℝ] W)
  (he : ∀ j k, g.tensor i z (D (e j)) (D (e k)) = if j = k then 1 else 0)

include hz he in
theorem divergence (s : NativeOrdered A.dimension 3 V)
    (t : NativeOrdered A.dimension 3 W)
    (h : ∀ a : Fin 3 → A.Model, t (fun j => D (a j)) = T (s a))
    (v : Fin 1 → A.Model) :
    nativeDivergenceContraction (V := fun _ => W) g i z t (fun j => D (v j)) =
      T (∑ j, s ![e j,e j,v 0]) := by
  let b := e.map D.toLinearEquiv
  have hb (j k : Fin A.dimension) :
      g.tensor i z (b j) (b k) = if j = k then 1 else 0 := he j k
  rw [nativeDivergenceContraction_apply,
    ← DeckConnection.trace_orthonormal A (fun _ => W) g i z hz b hb,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change t ![D (e j),D (e j),D (v 0)] = T (s ![e j,e j,v 0])
  have hslots := h ![e j,e j,v 0]
  have hv : (fun k : Fin 3 => D (![e j,e j,v 0] k)) =
      ![D (e j),D (e j),D (v 0)] := by
    funext k
    fin_cases k <;> rfl
  simpa only [hv] using hslots

include hz he in
theorem normalized_from_jets
    (C : LocalConnectionCoefficients A (fun _ => W))
    (a : A.Model → W × NativeAlternating A.dimension 2 W)
    (s0 : NativeOrdered A.dimension 1 V) (s2 : NativeOrdered A.dimension 3 V)
    (h0 : ∀ v : Fin 1 → A.Model,
      orderedCovariantTensor C i (fun y => normalizedScalarLift (A := A) (V := fun _ => W) i (a y)) z
        (fun j => D (v j)) = T (s0 v))
    (h2 : ∀ v : Fin 3 → A.Model,
      orderedCovariantTensor C i (fun y => normalizedFormLift (A := A) (V := fun _ => W) i (a y)) z
        (fun j => D (v j)) = T (s2 v))
    (v : Fin 1 → A.Model) :
    nativeNormalizedAdjoint g C i a z (fun j => D (v j)) =
      T (-(s0 v) - ∑ j, s2 ![e j,e j,v 0]) := by
  have hd := divergence A g i z hz e D T he s2
    (orderedCovariantTensor C i (fun y => normalizedFormLift (A := A) (V := fun _ => W) i (a y)) z)
    h2 v
  change -(orderedCovariantTensor C i
      (fun y => normalizedScalarLift (A := A) (V := fun _ => W) i (a y)) z
      (fun j => D (v j))) -
    nativeDivergenceContraction (V := fun _ => W) g i z
      (orderedCovariantTensor C i
        (fun y => normalizedFormLift (A := A) (V := fun _ => W) i (a y)) z)
      (fun j => D (v j)) = _
  rw [h0,hd,map_sub,map_neg]

#print axioms divergence
#print axioms normalized_from_jets
end P053.CrossMetricTrace
