import KnotHolonomy.ProofExecution20261021.Task0304ActualProductPatchBasis
import KnotHolonomy.ProofExecution20261021.Task0304ActualProductBallRelativeH1Zero

/-!
A genuine neighborhood basis in physical E4 for a closed codimension-two set
with actual normal-zero charts. Contractibility is proved from convex balls or
actual M199 product patches. Puncture pathconnectedness is proved from the
actual M208 puncture and physical homeomorphisms, including nonemptiness.

The optional open-subspace and arbitrary-universe ULift versions use only the
literal inherited subtype topology and explicit flattening/up/down maps.
No contractibility, connectedness, H1-vanishing, or path-replacement provider
is an input. The actual original packet's chart obligations are not discharged
here. SOURCE ONLY: no native Lean run, kernel acceptance, or adoption claimed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function
open KnotHolonomy.Unknotting
open scoped Topology

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualNormalComplementBasis

open KnotHolonomy.Geometry SurfaceLocalGeometry
open Task0304ActualProductBallMeridianIso
open Task0304ActualProductPatchBasis
open Task0304ActualProductBallRelativeH1Zero

/-- Flattening the literal subtype of an ambient subset, with the actual
physical point unchanged. Both topologies are inherited from E4. -/
def nestedPhysicalSubsetHomeomorph
    (V B : Set SphereChart.E4) (hBV : B ⊆ V) :
    ↥((fun y : ↥V => (y : SphereChart.E4)) ⁻¹' B) ≃ₜ ↥B where
  toFun y := ⟨y.val.val,y.property⟩
  invFun y := ⟨⟨y.val,hBV y.property⟩,y.property⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The actual ULift-down/up homeomorphism on a literal open-subspace subset.
The universe u is arbitrary; no replacement carrier or topology is chosen. -/
def liftedPhysicalSubsetHomeomorph
    (V : Set SphereChart.E4) (B : Set ↥V) :
    ↥((fun y : ULift.{u} ↥V => y.down) ⁻¹' B) ≃ₜ ↥B where
  toFun y := ⟨y.val.down,y.property⟩
  invFun y := ⟨ULift.up y.val,y.property⟩
  left_inv y := by
    apply Subtype.ext
    cases y.val
    rfl
  right_inv y := by
    apply Subtype.ext
    rfl
  continuous_toFun :=
    (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _

/-- M208's public actual subtype-of-ULift puncture theorem descends to the
literal physical patch minus the original K. Homeomorphisms preserve its
nonempty witness as well as its actual paths. -/
theorem physicalPatchPuncture_pathConnected :
    ∀ (c : Plane ≃L[ℝ] ℂ)
      (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
      (K : Set SphereChart.E4)
      (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
      (a : Plane) (D : ProductBallData c E a),
      PathConnectedSpace ↥(patchSet c E a D \ K) := by
  intro c E K hZero a D
  letI : PathConnectedSpace ↥(liftedPatchPunctureSet.{0} c E K a D) :=
    liftedPatchPuncture_pathConnected.{0} c E K hZero a D
  exact ((liftedPatchPunctureHomeomorph.{0} c E K a D).trans
    (Homeomorph.ulift (X := PuncturedPatch c E K a D))).pathConnectedSpace

/-- Physical E4 has the required small contractible neighborhoods, with
nonempty pathconnected literal complements. The chart input is geometric:
actual partial homeomorphisms with the whole original K as zero section. -/
theorem exists_physical_normalComplementBasis :
    ∀ (c : Plane ≃L[ℝ] ℂ)
      (K : Set SphereChart.E4) (hK : IsClosed K)
      (hCharts : ∀ y ∈ K,
        ∃ E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane),
          y ∈ E.source ∧ (E y).2 = 0 ∧
          (∀ z ∈ E.source, z ∈ K ↔ (E z).2 = 0))
      (x : SphereChart.E4) (O : Set SphereChart.E4)
      (hO : IsOpen O) (hxO : x ∈ O),
      ∃ U : Set SphereChart.E4,
        IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
        ContractibleSpace ↥U ∧ PathConnectedSpace ↥(U \ K) := by
  intro c K hK hCharts x O hO hxO
  by_cases hxK : x ∈ K
  · obtain ⟨E,hxE,hzero,hZero⟩ := hCharts x hxK
    obtain ⟨D,hxD,hDopen,hDO⟩ :=
      exists_productBallData_patch_subset_at_zero c E x hxE hzero O hO hxO
    exact ⟨patchSet c E (E x).1 D,hDopen,hxD,hDO,
      patch_contractible c E (E x).1 D,
      physicalPatchPuncture_pathConnected c E K hZero (E x).1 D⟩
  · have hopen : IsOpen (O ∩ Kᶜ) := hO.inter hK.isOpen_compl
    obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hopen x ⟨hxO,hxK⟩
    letI : ContractibleSpace ↥(Metric.ball x r) :=
      (convex_ball x r).contractibleSpace ⟨x,Metric.mem_ball_self hr⟩
    have hdiff : Metric.ball x r \ K = Metric.ball x r := by
      ext y
      constructor
      · exact fun hy => hy.1
      · exact fun hy => ⟨hy,(hsub hy).2⟩
    refine ⟨Metric.ball x r,Metric.isOpen_ball,Metric.mem_ball_self hr,
      fun y hy => (hsub hy).1,inferInstance,?_⟩
    rw [hdiff]
    infer_instance

/-- The basis inside any actual open subspace V. Its removed set is exactly
the preimage of the original physical K under the actual subtype inclusion. -/
theorem exists_openSubspace_normalComplementBasis :
    ∀ (c : Plane ≃L[ℝ] ℂ)
      (K : Set SphereChart.E4) (hK : IsClosed K)
      (hCharts : ∀ y ∈ K,
        ∃ E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane),
          y ∈ E.source ∧ (E y).2 = 0 ∧
          (∀ z ∈ E.source, z ∈ K ↔ (E z).2 = 0))
      (V : Set SphereChart.E4) (hV : IsOpen V)
      (x : ↥V) (O : Set ↥V) (hO : IsOpen O) (hxO : x ∈ O),
      ∃ U : Set ↥V,
        IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ ContractibleSpace ↥U ∧
        PathConnectedSpace
          ↥(U \ ((fun y : ↥V => (y : SphereChart.E4)) ⁻¹' K)) := by
  intro c K hK hCharts V hV x O hO hxO
  let W : Set SphereChart.E4 := (fun y : ↥V => (y : SphereChart.E4)) '' O
  have hW : IsOpen W := hV.isOpenMap_subtype_val O hO
  have hxW : (x : SphereChart.E4) ∈ W := ⟨x,hxO,rfl⟩
  obtain ⟨B,hB,hxB,hBW,hBC,hBPC⟩ :=
    exists_physical_normalComplementBasis c K hK hCharts x.val W hW hxW
  have hBV : B ⊆ V := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := hBW hy
    exact z.property
  let U : Set ↥V := (fun y : ↥V => (y : SphereChart.E4)) ⁻¹' B
  have hUO : U ⊆ O := by
    intro y hy
    obtain ⟨z,hz,hzy⟩ := hBW hy
    have hzy' : z = y := Subtype.ext hzy
    simpa only [hzy'] using hz
  letI : ContractibleSpace ↥B := hBC
  letI : PathConnectedSpace ↥(B \ K) := hBPC
  refine ⟨U,hB.preimage continuous_subtype_val,hxB,hUO,?_,?_⟩
  · exact (nestedPhysicalSubsetHomeomorph V B hBV).contractibleSpace
  · exact (nestedPhysicalSubsetHomeomorph V (B \ K)
      (fun y hy => hBV hy.1)).symm.pathConnectedSpace

/-- The same basis on the actual ULift of an actual open physical subspace,
in every universe. The removed set is exactly physical K pulled back along
down and the actual subtype inclusion. -/
theorem exists_liftedOpenSubspace_normalComplementBasis :
    ∀ (c : Plane ≃L[ℝ] ℂ)
      (K : Set SphereChart.E4) (hK : IsClosed K)
      (hCharts : ∀ y ∈ K,
        ∃ E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane),
          y ∈ E.source ∧ (E y).2 = 0 ∧
          (∀ z ∈ E.source, z ∈ K ↔ (E z).2 = 0))
      (V : Set SphereChart.E4) (hV : IsOpen V)
      (x : ULift.{u} ↥V) (O : Set (ULift.{u} ↥V))
      (hO : IsOpen O) (hxO : x ∈ O),
      ∃ U : Set (ULift.{u} ↥V),
        IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ ContractibleSpace ↥U ∧
        PathConnectedSpace
          ↥(U \ ((fun y : ULift.{u} ↥V => (y.down : SphereChart.E4)) ⁻¹' K)) := by
  intro c K hK hCharts V hV x O hO hxO
  let O' : Set ↥V := (Homeomorph.ulift (X := ↥V)).symm ⁻¹' O
  have hO' : IsOpen O' :=
    hO.preimage (Homeomorph.ulift (X := ↥V)).symm.continuous
  have hxO' : x.down ∈ O' := by
    change ULift.up x.down ∈ O
    simpa only [ULift.up_down] using hxO
  obtain ⟨B,hB,hxB,hBO,hBC,hBPC⟩ :=
    exists_openSubspace_normalComplementBasis c K hK hCharts V hV x.down O' hO' hxO'
  let U : Set (ULift.{u} ↥V) := (fun y : ULift.{u} ↥V => y.down) ⁻¹' B
  have hUO : U ⊆ O := by
    intro y hy
    have h : ULift.up y.down ∈ O := hBO hy
    simpa only [ULift.up_down] using h
  letI : ContractibleSpace ↥B := hBC
  letI : PathConnectedSpace
      ↥(B \ ((fun y : ↥V => (y : SphereChart.E4)) ⁻¹' K)) := hBPC
  refine ⟨U,hB.preimage continuous_uliftDown,hxB,hUO,?_,?_⟩
  · exact (liftedPhysicalSubsetHomeomorph.{u} V B).contractibleSpace
  · exact (liftedPhysicalSubsetHomeomorph.{u} V
      (B \ ((fun y : ↥V => (y : SphereChart.E4)) ⁻¹' K))).symm.pathConnectedSpace

end KnotHolonomy.ProofExecution20261021.Task0304ActualNormalComplementBasis


namespace KnotHolonomy.ProofExecution20261021.Task0304ActualNormalComplementBasis
open KnotHolonomy.Geometry SurfaceLocalGeometry

theorem native_data_full_type_00 :
    ((@nestedPhysicalSubsetHomeomorph : ∀ (V B : Set SphereChart.E4) (hBV : B ⊆ V),
    ↥((fun y : ↥V => (y : SphereChart.E4)) ⁻¹' B) ≃ₜ ↥B) = @nestedPhysicalSubsetHomeomorph) := rfl

theorem native_data_full_type_01 :
    ((@liftedPhysicalSubsetHomeomorph.{u} : ∀ (V : Set SphereChart.E4) (B : Set ↥V),
    ↥((fun y : ULift.{u} ↥V => y.down) ⁻¹' B) ≃ₜ ↥B) = @liftedPhysicalSubsetHomeomorph.{u}) := rfl

end KnotHolonomy.ProofExecution20261021.Task0304ActualNormalComplementBasis
