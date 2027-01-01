import P030ExactOutgoingActualGG37Port

/-! Original GG37 extension. The accepted GG37 prefix is imported unchanged.
All statements below use its genuine alternating star-fixed fibre and the
same D8 metric. No completion or global Sobolev equivalence is asserted. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261114.NormalizedTarget058

namespace P030PointwiseTarget
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (H : NativeHodgeTwoData A V) (g : NativeMetricData A) (B : NativeAdjointData A V)

abbrev SD (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :=
  Geometry.GG37.GenuineSDMetric A V H i z
    (Geometry.GG37.nativeMetricFrameCLE A g i z hz)
    (Geometry.GG37.nativeColour A V B i)
abbrev Ordered (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :=
  OrderedTarget (V i) (SD A V H g B i z hz)
abbrev Exterior (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :=
  ExteriorTarget (V i) (SD A V H g B i z hz)

/-- Literal ordered tuples are in bijection with the sixteen ordered pairs. -/
theorem function_slots_eq_double (i : A.Chart) (e : Fin 4 → A.Model)
    (T : NativeAlternating A.dimension 2 (V i)) :
    (∑ s : Fin 2 → Fin 4, ‖T (fun j => e (s j))‖^2) =
      ∑ a : Fin 4, ∑ b : Fin 4, ‖T ![e a,e b]‖^2 := by
  let E : (Fin 2 → Fin 4) ≃ Fin 4 × Fin 4 :=
    { toFun := fun f => (f 0,f 1)
      invFun := fun p => ![p.1,p.2]
      left_inv := by intro f; funext j; fin_cases j <;> rfl
      right_inv := by intro p; rfl }
  have h := Fintype.sum_equiv E
    (fun s : Fin 2 → Fin 4 => ‖T (fun j => e (s j))‖^2)
    (fun p : Fin 4 × Fin 4 => ‖T ![e p.1,e p.2]‖^2) (by
      intro s
      apply congrArg (fun w : Fin 2 → A.Model => ‖T w‖^2)
      funext j
      fin_cases j <;> rfl)
  exact h.trans (Fintype.sum_prod_type _)

structure Data where
  U : ∀ i z (hz : z ∈ A.domain i),
    Ordered A V H g B i z hz ≃ₗᵢ[ℝ] Exterior A V H g B i z hz
  apply_formula : ∀ i z hz (p : Ordered A V H g B i z hz),
    U i z hz p = (-(WithLp.ofLp p).1, Real.sqrt 2 • (WithLp.ofLp p).2)
  inverse_formula : ∀ i z hz (p : Exterior A V H g B i z hz),
    (U i z hz).symm p = WithLp.toLp 2 (-p.1,(Real.sqrt 2)⁻¹ • p.2)
  source_norm : ∀ i z hz (p : Ordered A V H g B i z hz),
    ‖p‖^2 = ‖(WithLp.ofLp p).1‖^2 +
      ∑ s : Fin 2 → Fin A.dimension,
        ‖(WithLp.ofLp p).2.val (fun j => Geometry.GG37.nativeMetricFrame A g i z (s j))‖^2
  target_norm : ∀ i z hz (p : Exterior A V H g B i z hz),
    ‖p‖^2 = ‖p.1‖^2 + ‖p.2‖^2 / 2
  ordered_six : ∀ (i : A.Chart) (e : Fin 4 → A.Model)
    (T : NativeAlternating A.dimension 2 (V i)),
    (∑ a : Fin 4, ∑ b : Fin 4, ‖T ![e a,e b]‖^2) =
      2 * ∑ k : Fin 6, ‖actualTwoFormFrameCoefficient T e k‖^2
  frame_metric : ∀ i z (hz : z ∈ A.domain i) (a b : Fin A.dimension),
    g.tensor i z (Geometry.GG37.nativeMetricFrame A g i z a)
      (Geometry.GG37.nativeMetricFrame A g i z b) = if a = b then 1 else 0

/-- All laws are constructed from the existing actual metric and tensor
algebra, before any particular physical input is substituted. -/
def construct : Data A V H g B where
  U := Geometry.GG37.actualPointwiseMetricNormalization A V H g B
  apply_formula := by intro i z hz p; rfl
  inverse_formula := by intro i z hz p; rfl
  source_norm := by
    intro i z hz p
    exact (ordered_norm_sq (V i) (SD A V H g B i z hz) p).trans
      (congrArg (fun t : ℝ => ‖(WithLp.ofLp p).1‖^2 + t)
        (Geometry.GG37.actualGenuineMetric_norm_sq A V H g B i z hz (WithLp.ofLp p).2))
  target_norm := by
    intro i z hz p
    exact exterior_norm_sq (V i) (SD A V H g B i z hz) p
  ordered_six := by
    intro i e T
    exact actualTwoForm_ordered_norm_sq T e
  frame_metric := Geometry.GG37.nativeMetricFrame_orthonormal A g

end P030PointwiseTarget

open Set Function MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance p030OriginalGG37Topology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance p030OriginalGG37Measurable : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance p030OriginalGG37Borel : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "B" => (P).D28.native

/-- The frozen GG37 output on the exact original C0, D8, D28 and same Hodge. -/
abbrev GG37Data := P030PointwiseTarget.Data A F H Q.D8.metric B

namespace Geometry.GG37
/-- New material original producer, extending the accepted source prefix. -/
def originalBuild : GG37Data x d n S hS hAb pos anchor hn Q hReduction :=
  P030PointwiseTarget.construct A F H Q.D8.metric B

/-- The target metric equals the six independent alternating coefficients;
the half factor is justified by the same sixteen/six identity. -/
theorem originalExterior_norm_six
    (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i)
    (p : P030PointwiseTarget.Exterior A F H Q.D8.metric B i z hz) :
    ‖p‖^2 = ‖p.1‖^2 + ∑ k : Fin 6,
      ‖actualTwoFormFrameCoefficient p.2.val
        (nativeMetricFrame A Q.D8.metric i z) k‖^2 := by
  have hnorm := actualGenuineMetric_norm_sq A F H Q.D8.metric B i z hz p.2
  have hslots := P030PointwiseTarget.function_slots_eq_double A F i
    (nativeMetricFrame A Q.D8.metric i z) p.2.val
  have hsix := actualTwoForm_ordered_norm_sq p.2.val
    (nativeMetricFrame A Q.D8.metric i z)
  have htwo := hnorm.trans (hslots.trans hsix)
  have htarget := (originalBuild x d n S hS hAb pos anchor hn Q hReduction).target_norm i z hz p
  calc
    ‖p‖^2 = ‖p.1‖^2 + ‖p.2‖^2 / 2 := htarget
    _ = _ := by rw [htwo]; ring

end Geometry.GG37

#print axioms Geometry.GG37.originalBuild
#print axioms Geometry.GG37.originalExterior_norm_six
end KnotHolonomy.ContractRevision20261117.SourceForward0306
