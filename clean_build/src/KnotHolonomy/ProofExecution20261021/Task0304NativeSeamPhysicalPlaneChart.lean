import KnotHolonomy.ProofExecution20261021.Task0304NativeSeamPlaneDifferential
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section
set_option autoImplicit false
open Set Function _root_.Topology Manifold IsManifold
open scoped Topology Manifold
open KnotHolonomy.ProofExecution20261021.Task0304NativeSeamPlaneDifferential

universe u
namespace KnotHolonomy.ProofExecution20261021.Task0304NativeSeamPhysicalPlaneChart

theorem native_seam_physical_plane_chart
    (eta : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    (G : Circle × ↥(⟨Set.Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) →
      EuclideanSpace ℝ (Fin 4))
    (hmem : ∀ x : Circle × ↥(⟨Set.Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ),
      G x ∈ K)
    (hopen : _root_.Topology.IsOpenEmbedding
      (fun x : Circle × ↥(⟨Set.Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) =>
        (⟨G x, hmem x⟩ : ↥K)))
    (p : Circle × ↥(⟨Set.Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) :
    ∃ chi : OpenPartialHomeomorph (ULift.{u} ↥K) (EuclideanSpace ℝ (Fin 2)),
      chi.target = seam_plane_to_native_model ⁻¹'
        (extChartAt ((𝓡 1).prod (𝓘(ℝ))) p).target ∧
      (∀ z : EuclideanSpace ℝ (Fin 2), (chi.symm z).down.val =
        G ((extChartAt ((𝓡 1).prod (𝓘(ℝ))) p).symm (seam_plane_to_native_model z))) ∧
      (ULift.up (⟨G p, hmem p⟩ : ↥K) : ULift.{u} ↥K) ∈ chi.source ∧
      chi (ULift.up (⟨G p, hmem p⟩ : ↥K) : ULift.{u} ↥K) =
        seam_plane_to_native_model.symm ((extChartAt ((𝓡 1).prod (𝓘(ℝ))) p) p) := by
  let N := Circle × ↥(⟨Set.Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)
  let H := ModelProd (EuclideanSpace ℝ (Fin 1)) ℝ
  let V := EuclideanSpace ℝ (Fin 1) × ℝ
  let I := (𝓡 1).prod (𝓘(ℝ))
  letI : Nonempty N := ⟨p⟩
  let j : N → ↥K := fun x => ⟨G x, hmem x⟩
  let J : OpenPartialHomeomorph N ↥K := hopen.toOpenPartialHomeomorph j
  let t : OpenPartialHomeomorph N H := chartAt H p
  let R : H ≃ₜ V := by
    change V ≃ₜ V
    exact Homeomorph.refl V
  have hRinv : ∀ x : V, R.symm x = I.symm x := by
    rintro ⟨a, b⟩
    rfl
  let A : H ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    R.trans seam_plane_to_native_model.symm.toHomeomorph
  let P : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 2)) :=
    t.transHomeomorph A
  let uK : ULift.{u} ↥K ≃ₜ ↥K := Homeomorph.ulift
  let chi : OpenPartialHomeomorph (ULift.{u} ↥K) (EuclideanSpace ℝ (Fin 2)) :=
    uK.toOpenPartialHomeomorph.trans (J.symm.trans P)
  have hIrange : Set.range I = Set.univ := by
    change Set.range ((𝓘(ℝ, EuclideanSpace ℝ (Fin 1))).prod (𝓘(ℝ, ℝ))) = Set.univ
    rw [ModelWithCorners.range_prod]
    simp
  have hPtarget : P.target = seam_plane_to_native_model ⁻¹' (extChartAt I p).target := by
    ext z
    change R.symm (seam_plane_to_native_model z) ∈ t.target ↔
      seam_plane_to_native_model z ∈ (extChartAt I p).target
    rw [extChartAt_target, hIrange]
    change R.symm (seam_plane_to_native_model z) ∈ t.target ↔
      I.symm (seam_plane_to_native_model z) ∈ t.target ∧
        seam_plane_to_native_model z ∈ Set.univ
    rw [hRinv (seam_plane_to_native_model z)]
    simp
  have hJtarget : J.symm.target = Set.univ := by
    change J.source = Set.univ
    simp only [J, _root_.Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]
  have huTarget : uK.toOpenPartialHomeomorph.target = Set.univ := rfl
  have htarget : chi.target = seam_plane_to_native_model ⁻¹' (extChartAt I p).target := by
    calc
      chi.target = (J.symm.trans P).target ∩
          (J.symm.trans P).symm ⁻¹' uK.toOpenPartialHomeomorph.target :=
        OpenPartialHomeomorph.trans_target _ _
      _ = (J.symm.trans P).target := by rw [huTarget]; simp
      _ = P.target ∩ P.symm ⁻¹' J.symm.target :=
        OpenPartialHomeomorph.trans_target _ _
      _ = P.target := by rw [hJtarget]; simp
      _ = seam_plane_to_native_model ⁻¹' (extChartAt I p).target := hPtarget
  have hfullinv : ∀ z : EuclideanSpace ℝ (Fin 2),
      chi.symm z = ULift.up (j ((extChartAt I p).symm (seam_plane_to_native_model z))) := by
    intro z
    apply ULift.ext
    apply Subtype.ext
    change G (t.symm (R.symm (seam_plane_to_native_model z))) =
      G ((extChartAt I p).symm (seam_plane_to_native_model z))
    change G (t.symm (R.symm (seam_plane_to_native_model z))) =
      G (t.symm (I.symm (seam_plane_to_native_model z)))
    rw [hRinv (seam_plane_to_native_model z)]
  let q0 := seam_plane_to_native_model.symm ((extChartAt I p) p)
  have hq0 : q0 ∈ chi.target := by
    rw [htarget]
    change seam_plane_to_native_model
      (seam_plane_to_native_model.symm ((extChartAt I p) p)) ∈ (extChartAt I p).target
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact mem_extChartAt_target (I := I) p
  have hcenterInv : chi.symm q0 = (ULift.up (⟨G p, hmem p⟩ : ↥K) : ULift.{u} ↥K) := by
    calc
      chi.symm q0 = ULift.up (j ((extChartAt I p).symm (seam_plane_to_native_model q0))) :=
        hfullinv q0
      _ = ULift.up (j p) := by
        dsimp only [q0]
        rw [ContinuousLinearEquiv.apply_symm_apply, extChartAt_to_inv]
      _ = (ULift.up (⟨G p, hmem p⟩ : ↥K) : ULift.{u} ↥K) := rfl
  refine ⟨chi, htarget, ?_, ?_, ?_⟩
  · intro z
    exact congrArg (fun x : ULift.{u} ↥K => x.down.val) (hfullinv z)
  · rw [← hcenterInv]
    exact chi.map_target hq0
  · rw [← hcenterInv]
    exact chi.right_inv hq0

end KnotHolonomy.ProofExecution20261021.Task0304NativeSeamPhysicalPlaneChart
