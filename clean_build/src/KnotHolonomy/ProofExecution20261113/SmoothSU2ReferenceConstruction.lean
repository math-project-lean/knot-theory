import KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame
import KnotHolonomy.ProofExecution20261113.LocalTangentCalculus
import KnotHolonomy.FullContracts20261013.ASDConfiguration
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Module
open scoped BigOperators Topology ContDiff Manifold Bundle Matrix
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame

namespace KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
run_cmd do let err ← IO.getStderr; err.putStrLn "B65_BOUNDARY:BEGIN:NOT_PASS"; err.flush

universe u
local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiff_mul := by
    have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
        (@id (ℂ × ℂ)) := by
      rw [contMDiff_prod_module_iff, ← contMDiff_prod_iff]
      exact contMDiff_id
    exact (show ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) from contDiff_mul).contMDiff.comp h

local instance : ContMDiffSMul 𝓘(ℝ, ℂ) 𝓘(ℝ, SU2Model) ∞ ℂ SU2Model where
  contMDiff_smul := by
    have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, ℂ × SU2Model) ∞
        (@id (ℂ × SU2Model)) := by
      rw [contMDiff_prod_module_iff, ← contMDiff_prod_iff]
      exact contMDiff_id
    exact (show ContDiff ℝ ∞ (fun p : ℂ × SU2Model => p.1 • p.2) from contDiff_smul).contMDiff.comp h

local instance : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiffAt_inv₀ x hx := (contDiffAt_inv ℝ hx).contMDiffAt

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G)

/-- The phase of the original normalized determinant on the two columns of the
actual pointwise unitary frame. This is defined at every ambient point; its
smoothness will only be asserted on the frame domain. -/
private def frameDelta (a q : Completion.Ambient d) : ℂ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let F := localUnitaryFrame E a q
  exact E.bundle.determinant q ![F.symm (EuclideanSpace.single 0 1),
    F.symm (EuclideanSpace.single 1 1)]

/-- The phase has unit modulus even outside the frame domain: only the
pointwise isometry and the original normalized determinant are used. -/
private theorem frameDelta_norm_sq (a q : Completion.Ambient d) :
    ‖frameDelta E a q‖ ^ 2 = 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let F := localUnitaryFrame E a q
  have h := E.bundle.determinant_normalized q
    (F.symm (EuclideanSpace.single 0 1))
    (F.symm (EuclideanSpace.single 1 1))
  simpa [frameDelta, F, EuclideanSpace.inner_single_left, PiLp.single_apply] using h

private theorem frameDelta_ne_zero (a q : Completion.Ambient d) :
    frameDelta E a q ≠ 0 := by
  intro h
  have hnorm := frameDelta_norm_sq E a q
  simp [h] at hnorm

private theorem frameDelta_norm (a q : Completion.Ambient d) :
    ‖frameDelta E a q‖ = 1 := by
  have h := frameDelta_norm_sq E a q
  have hn := norm_nonneg (frameDelta E a q)
  nlinarith

/-- Multiplication by the actual determinant phase is a complex linear isometry. -/
private def phaseIsometry (a q : Completion.Ambient d) : ℂ ≃ₗᵢ[ℂ] ℂ where
  toLinearEquiv := (Units.mk0 (frameDelta E a q) (frameDelta_ne_zero E a q)).mulLeftLinearEquiv ℂ ℂ
  norm_map' z := by
    simp [Units.mulLeftLinearEquiv_apply, norm_mul, frameDelta_norm]

/-- The diagonal phase on the original Euclidean rank-two model. -/
private def diagonalPhase (a q : Completion.Ambient d) : SU2Model ≃ₗᵢ[ℂ] SU2Model :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i : Fin 2 =>
    if i = 0 then phaseIsometry E a q else LinearIsometryEquiv.refl ℂ ℂ)

/-- The actual determinant-one candidate frame. -/
private def normalizedFrame (a q : Completion.Ambient d) :
    E.AmbientFiber q ≃ₗᵢ[ℂ] SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (localUnitaryFrame E a q).trans (diagonalPhase E a q)

/-- Bilinearity of the supplied continuous alternating map, with the literal
`Fin 2` tuple used by the original determinant. -/
private theorem determinant_pair_add_left (q : Completion.Ambient d)
    (x y z : E.AmbientFiber q) :
    letI := G.ambientCharts
    E.bundle.determinant q ![x + y, z] =
      E.bundle.determinant q ![x, z] + E.bundle.determinant q ![y, z] := by
  letI := G.ambientCharts
  let D := (E.bundle.determinant q).toAlternatingMap
  have h := D.map_update_add ![x, z] 0 x y
  have hxy : Function.update ![x, z] 0 (x + y) = ![x + y, z] := by
    funext i; fin_cases i <;> simp
  have hx : Function.update ![x, z] 0 x = ![x, z] := by
    funext i; fin_cases i <;> simp
  have hy : Function.update ![x, z] 0 y = ![y, z] := by
    funext i; fin_cases i <;> simp
  simpa [D, hxy, hx, hy] using h

private theorem determinant_pair_add_right (q : Completion.Ambient d)
    (x y z : E.AmbientFiber q) :
    letI := G.ambientCharts
    E.bundle.determinant q ![x, y + z] =
      E.bundle.determinant q ![x, y] + E.bundle.determinant q ![x, z] := by
  letI := G.ambientCharts
  let D := (E.bundle.determinant q).toAlternatingMap
  have h := D.map_update_add ![x, y] 1 y z
  have hyz : Function.update ![x, y] 1 (y + z) = ![x, y + z] := by
    funext i; fin_cases i <;> simp
  have hy : Function.update ![x, y] 1 y = ![x, y] := by
    funext i; fin_cases i <;> simp
  have hz : Function.update ![x, y] 1 z = ![x, z] := by
    funext i; fin_cases i <;> simp
  simpa [D, hyz, hy, hz] using h

private theorem determinant_pair_smul_left (q : Completion.Ambient d)
    (c : ℂ) (x y : E.AmbientFiber q) :
    letI := G.ambientCharts
    E.bundle.determinant q ![c • x, y] = c * E.bundle.determinant q ![x, y] := by
  letI := G.ambientCharts
  let D := (E.bundle.determinant q).toAlternatingMap
  have h := D.map_update_smul ![x, y] 0 c x
  have hc : Function.update ![x, y] 0 (c • x) = ![c • x, y] := by
    funext i; fin_cases i <;> simp
  have hx : Function.update ![x, y] 0 x = ![x, y] := by
    funext i; fin_cases i <;> simp
  simpa [D, hc, hx, smul_eq_mul] using h

private theorem determinant_pair_smul_right (q : Completion.Ambient d)
    (c : ℂ) (x y : E.AmbientFiber q) :
    letI := G.ambientCharts
    E.bundle.determinant q ![x, c • y] = c * E.bundle.determinant q ![x, y] := by
  letI := G.ambientCharts
  let D := (E.bundle.determinant q).toAlternatingMap
  have h := D.map_update_smul ![x, y] 1 c y
  have hc : Function.update ![x, y] 1 (c • y) = ![x, c • y] := by
    funext i; fin_cases i <;> simp
  have hy : Function.update ![x, y] 1 y = ![x, y] := by
    funext i; fin_cases i <;> simp
  simpa [D, hc, hy, smul_eq_mul] using h

private theorem determinant_pair_self (q : Completion.Ambient d) (x : E.AmbientFiber q) :
    letI := G.ambientCharts
    E.bundle.determinant q ![x, x] = 0 := by
  letI := G.ambientCharts
  exact (E.bundle.determinant q).map_eq_zero_of_eq ![x, x] (by simp) Fin.zero_ne_one

private theorem determinant_pair_swap (q : Completion.Ambient d) (x y : E.AmbientFiber q) :
    letI := G.ambientCharts
    E.bundle.determinant q ![y, x] = - E.bundle.determinant q ![x, y] := by
  letI := G.ambientCharts
  have h := (E.bundle.determinant q).toAlternatingMap.map_swap ![x, y] Fin.zero_ne_one
  have hswap : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by
    funext i; fin_cases i <;> simp
  simpa [hswap] using h

/-- Finite expansion in the literal `EuclideanSpace ℂ (Fin 2)` basis. -/
private theorem model_fin_two_expansion (z : SU2Model) :
    z = z 0 • EuclideanSpace.single 0 1 + z 1 • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp [PiLp.single_apply]

/-- The original supplied determinant, in the actual unitary frame. -/
private theorem frame_determinant_expansion (a q : Completion.Ambient d)
    (z w : SU2Model) :
    letI := G.ambientCharts; letI := G.ambientManifold
    E.bundle.determinant q ![(localUnitaryFrame E a q).symm z,
        (localUnitaryFrame E a q).symm w] =
      frameDelta E a q * (z 0 * w 1 - z 1 * w 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let F := localUnitaryFrame E a q
  let e0 := F.symm (EuclideanSpace.single 0 1)
  let e1 := F.symm (EuclideanSpace.single 1 1)
  have hz : F.symm z = z 0 • e0 + z 1 • e1 := by
    rw [model_fin_two_expansion z]
    simp [e0, e1]
  have hw : F.symm w = w 0 • e0 + w 1 • e1 := by
    rw [model_fin_two_expansion w]
    simp [e0, e1]
  change E.bundle.determinant q ![F.symm z, F.symm w] = _
  rw [hz, hw, determinant_pair_add_left, determinant_pair_add_right,
    determinant_pair_add_right]
  simp only [determinant_pair_smul_left, determinant_pair_smul_right,
    determinant_pair_self, mul_zero, add_zero, zero_add]
  rw [determinant_pair_swap E q e0 e1]
  have hδ : E.bundle.determinant q ![e0, e1] = frameDelta E a q := by
    rfl
  rw [hδ]
  ring

/-- The four literal coordinate values of the diagonal map and its inverse. -/
private theorem diagonalPhase_apply_zero (a q : Completion.Ambient d) (z : SU2Model) :
    diagonalPhase E a q z 0 = frameDelta E a q * z 0 := by
  simp [diagonalPhase, phaseIsometry, Units.mulLeftLinearEquiv_apply]

private theorem diagonalPhase_apply_one (a q : Completion.Ambient d) (z : SU2Model) :
    diagonalPhase E a q z 1 = z 1 := by
  simp [diagonalPhase]

private theorem diagonalPhase_symm_zero (a q : Completion.Ambient d) (z : SU2Model) :
    (diagonalPhase E a q).symm z 0 = (frameDelta E a q)⁻¹ * z 0 := by
  have h : (phaseIsometry E a q).symm (z 0) = (frameDelta E a q)⁻¹ * z 0 := by
    apply (phaseIsometry E a q).injective
    simp [phaseIsometry, Units.mulLeftLinearEquiv_apply, mul_assoc, frameDelta_ne_zero]
  simpa [diagonalPhase] using h

private theorem diagonalPhase_symm_one (a q : Completion.Ambient d) (z : SU2Model) :
    (diagonalPhase E a q).symm z 1 = z 1 := by
  simpa [diagonalPhase] using
    (show (LinearIsometryEquiv.refl ℂ ℂ).symm (z 1) = z 1 from rfl)

/-- The forward and inverse maps are the original isometries composed with
actual diagonal phase maps, pointwise on the whole ambient space. -/
private theorem normalizedFrame_forward (a q : Completion.Ambient d) (v : E.AmbientFiber q) :
    normalizedFrame E a q v = diagonalPhase E a q (localUnitaryFrame E a q v) := by
  rfl

private theorem normalizedFrame_inverse (a q : Completion.Ambient d) (z : SU2Model) :
    (normalizedFrame E a q).symm z =
      (localUnitaryFrame E a q).symm ((diagonalPhase E a q).symm z) := by
  rfl

private theorem normalizedFrame_preserves_inner (a q : Completion.Ambient d)
    (v w : E.AmbientFiber q) :
    inner ℂ (normalizedFrame E a q v) (normalizedFrame E a q w) = inner ℂ v w := by
  exact (normalizedFrame E a q).inner_map_map v w

/-- Normalization gives the supplied determinant exactly, not merely up to a
phase, on both inverse-frame columns and hence on arbitrary two vectors. -/
private theorem normalizedFrame_determinant (a q : Completion.Ambient d)
    (z w : SU2Model) :
    letI := G.ambientCharts; letI := G.ambientManifold
    E.bundle.determinant q ![(normalizedFrame E a q).symm z,
      (normalizedFrame E a q).symm w] = z 0 * w 1 - z 1 * w 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [normalizedFrame_inverse, normalizedFrame_inverse, frame_determinant_expansion]
  rw [diagonalPhase_symm_zero, diagonalPhase_symm_one,
    diagonalPhase_symm_zero, diagonalPhase_symm_one]
  have hδ := frameDelta_ne_zero E a q
  field_simp

/-- A global section, using the pointwise frame everywhere.  Smoothness is
proved from the support of the cutoff rather than assumed of the frame outside
its domain. -/
private def cutoffColumn (a : Completion.Ambient d)
    (χ : Completion.Ambient d → ℝ) (i : Fin 2) :
    (q : Completion.Ambient d) → E.AmbientFiber q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact fun q => χ q • ((localUnitaryFrame E a q).symm (EuclideanSpace.single i 1))

private theorem cutoffColumn_eq_frame_of_one (a q : Completion.Ambient d)
    (χ : Completion.Ambient d → ℝ) (hχ : χ q = 1) (i : Fin 2) :
    cutoffColumn E a χ i q =
      (localUnitaryFrame E a q).symm (EuclideanSpace.single i 1) := by
  simp [cutoffColumn, hχ]

private theorem cutoff_determinant_eq_phase_of_one (a q : Completion.Ambient d)
    (χ : Completion.Ambient d → ℝ) (hχ : χ q = 1) :
    (by letI := G.ambientCharts
        exact E.bundle.determinant q ![cutoffColumn E a χ 0 q, cutoffColumn E a χ 1 q]) =
      frameDelta E a q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  simp [frameDelta, cutoffColumn, hχ]

/-- The pointwise inverse frame column is smooth on the frame domain. -/
private theorem frameColumn_contMDiffAt (a q : Completion.Ambient d)
    (i : Fin 2) (hq : q ∈ frameDomain E a) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, (localUnitaryFrame E a x).symm
        (EuclideanSpace.single i 1)⟩ : TotalSpace SU2Model E.AmbientFiber)) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let U := frameDomain E a
  have hU : IsOpen U := (localUnitaryFrame_spec E a).1
  have hinv := (localUnitaryFrame_spec E a).2.2.2
  have hpoint : (q, EuclideanSpace.single i 1) ∈ U ×ˢ (Set.univ : Set SU2Model) :=
    ⟨hq, Set.mem_univ _⟩
  have hopen : IsOpen (U ×ˢ (Set.univ : Set SU2Model)) := hU.prod isOpen_univ
  have hinvat := (hinv _ hpoint).contMDiffAt (hopen.mem_nhds hpoint)
  exact hinvat.comp q (contMDiffAt_id.prodMk (contMDiffAt_const (c := EuclideanSpace.single i 1)))

/-- Support-localized columns are actual global smooth ambient sections. -/
private theorem cutoffColumn_contMDiff (a q : Completion.Ambient d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (χ : SmoothBumpFunction (𝓡 4) q)
      (hχ : tsupport χ ⊆ frameDomain E a) (i : Fin 2),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, cutoffColumn E a χ i x⟩ : TotalSpace SU2Model E.AmbientFiber)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  intro χ hχ i
  change ∀ x, ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
    (fun x => (⟨x, cutoffColumn E a χ i x⟩ : TotalSpace SU2Model E.AmbientFiber)) x
  intro x
  by_cases hx : x ∈ tsupport χ
  · have hs := frameColumn_contMDiffAt E a x i (hχ hx)
    simpa [cutoffColumn] using χ.contMDiffAt.smul_section hs
  · have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      have hy' : y ∉ support χ := fun h => hy (subset_closure h)
      simpa [Function.mem_support] using hy'
    apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := SU2Model)
      (E := E.AmbientFiber) (n := ∞) ℝ).congr_of_eventuallyEq
    filter_upwards [hzero] with y hy
    simp [cutoffColumn, hy, Bundle.zeroSection]

/-- The original global-section determinant hypothesis is applied only after
constructing two global smooth cutoff sections. -/
private theorem frameDelta_contMDiffAt (a q : Completion.Ambient d)
    (hq : q ∈ frameDomain E a) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (frameDelta E a) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  have hU := (localUnitaryFrame_spec E a).1
  obtain ⟨χ, -, hχU⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp (hU.mem_nhds hq)
  have h0 := cutoffColumn_contMDiff E a q χ hχU 0
  have h1 := cutoffColumn_contMDiff E a q χ hχU 1
  have hdet := E.bundle.determinant_smooth (cutoffColumn E a χ 0)
    (cutoffColumn E a χ 1) h0 h1
  apply hdet.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [χ.eventuallyEq_one] with x hx
  exact (cutoff_determinant_eq_phase_of_one E a x χ hx).symm

/-- Joint smoothness of a diagonal model map with a smooth scalar coefficient. -/
private theorem diagonalModel_contMDiffOn (a : Completion.Ambient d)
    (c : Completion.Ambient d → ℂ)
    (hc : letI := G.ambientCharts; letI := G.ambientManifold
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ c (frameDomain E a)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : Completion.Ambient d × SU2Model =>
        (p.1, (c p.1 * p.2 0) • (EuclideanSpace.single 0 1 : SU2Model) +
          p.2 1 • (EuclideanSpace.single 1 1 : SU2Model)))
      (frameDomain E a ×ˢ (Set.univ : Set SU2Model)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let U := frameDomain E a ×ˢ (Set.univ : Set SU2Model)
  have hfst : MapsTo Prod.fst U (frameDomain E a) := fun p hp => hp.1
  have hc' : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, ℂ) ∞
      (fun p : Completion.Ambient d × SU2Model => c p.1) U :=
    hc.comp contMDiffOn_fst hfst
  have hz0 : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, ℂ) ∞
      (fun p : Completion.Ambient d × SU2Model => p.2 0) U := by
    simpa only [Function.comp_def] using!
      ((EuclideanSpace.proj 0 : SU2Model →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_snd : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞ Prod.snd U)
  have hz1 : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, ℂ) ∞
      (fun p : Completion.Ambient d × SU2Model => p.2 1) U := by
    simpa only [Function.comp_def] using!
      ((EuclideanSpace.proj 1 : SU2Model →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_snd : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞ Prod.snd U)
  exact contMDiffOn_fst.prodMk (((hc'.mul hz0).smul contMDiffOn_const).add
    (hz1.smul contMDiffOn_const))

private theorem frameDelta_contMDiffOn (a : Completion.Ambient d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (frameDelta E a) (frameDomain E a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q hq
  exact (frameDelta_contMDiffAt E a q hq).contMDiffWithinAt

private theorem diagonalPhase_joint_smooth (a : Completion.Ambient d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : Completion.Ambient d × SU2Model => (p.1, diagonalPhase E a p.1 p.2))
      (frameDomain E a ×ˢ (Set.univ : Set SU2Model)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply (diagonalModel_contMDiffOn E a (frameDelta E a) (frameDelta_contMDiffOn E a)).congr
  intro p hp
  congr 1
  ext i
  fin_cases i <;> simp [diagonalPhase_apply_zero, diagonalPhase_apply_one, PiLp.single_apply]

private theorem diagonalPhase_inverse_joint_smooth (a : Completion.Ambient d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : Completion.Ambient d × SU2Model => (p.1, (diagonalPhase E a p.1).symm p.2))
      (frameDomain E a ×ˢ (Set.univ : Set SU2Model)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hδ := frameDelta_contMDiffOn E a
  have hinv : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun q => (frameDelta E a q)⁻¹) (frameDomain E a) :=
    hδ.inv₀ (fun q hq => frameDelta_ne_zero E a q)
  apply (diagonalModel_contMDiffOn E a _ hinv).congr
  intro p hp
  congr 1
  ext i
  fin_cases i <;> simp [diagonalPhase_symm_zero, diagonalPhase_symm_one, PiLp.single_apply]

/-- Both total maps use the exact same B57 domain and original bundle topology. -/
private theorem normalizedFrame_joint_smooth (a : Completion.Ambient d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : TotalSpace SU2Model E.AmbientFiber =>
        (p.proj, normalizedFrame E a p.proj p.snd))
      ((Bundle.TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Completion.Ambient d) ⁻¹'
        frameDomain E a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hF := (localUnitaryFrame_spec E a).2.2.1
  have hdiag := diagonalPhase_joint_smooth E a
  have hmaps : MapsTo
      (fun p : TotalSpace SU2Model E.AmbientFiber => (p.proj, localUnitaryFrame E a p.proj p.snd))
      ((Bundle.TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Completion.Ambient d) ⁻¹'
        frameDomain E a) (frameDomain E a ×ˢ (Set.univ : Set SU2Model)) := by
    intro p hp
    exact ⟨hp, Set.mem_univ _⟩
  simpa [Function.comp_def, normalizedFrame_forward] using hdiag.comp hF hmaps

private theorem normalizedFrame_inverse_joint_smooth (a : Completion.Ambient d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : Completion.Ambient d × SU2Model =>
        (⟨p.1, (normalizedFrame E a p.1).symm p.2⟩ : TotalSpace SU2Model E.AmbientFiber))
      (frameDomain E a ×ˢ (Set.univ : Set SU2Model)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hF := (localUnitaryFrame_spec E a).2.2.2
  have hdiag := diagonalPhase_inverse_joint_smooth E a
  have hmaps : MapsTo
      (fun p : Completion.Ambient d × SU2Model => (p.1, (diagonalPhase E a p.1).symm p.2))
      (frameDomain E a ×ˢ (Set.univ : Set SU2Model))
      (frameDomain E a ×ˢ (Set.univ : Set SU2Model)) := by
    intro p hp
    exact ⟨hp.1, Set.mem_univ _⟩
  simpa [Function.comp_def, normalizedFrame_inverse] using hF.comp hdiag hmaps

/-- The smooth bundle instance is the actual pullback along the original
smooth complement inclusion, with the ambient topology and dictionaries. -/
private theorem originalFiberSmooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  let f : ContMDiffMap (𝓡 4) (𝓡 4) (ASDGeometry.Complement G) (Completion.Ambient d) ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val⟩
  exact ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) f

/-- Restriction of the actual ambient normalized isometry, not a new bundle
or a separately assumed frame on the complement. -/
private def restrictedFrame (a q : ASDGeometry.Complement G) : E.Fiber q ≃ₗᵢ[ℂ] SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact normalizedFrame E a.val q.val

/-- Flat local differentiation in the normalized frame, defined at all points
and on every section; the derivative laws are asserted only on its domain. -/
private def localDerivative (a : ASDGeometry.Complement G)
    (σ : (q : ASDGeometry.Complement G) → E.Fiber q)
    (q : ASDGeometry.Complement G) : TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let Q : ASDGeometry.Complement G → SU2Model := fun x => restrictedFrame E a x (σ x)
  exact (((restrictedFrame E a q).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)).comp
    (mvfderiv (𝓡 4) Q q)

run_cmd do let err ← IO.getStderr; err.putStrLn "B65_BOUNDARY:FRAME_DRAFT_END:NOT_PASS"; err.flush

/-- The cover uses the actual open complement and the original ambient frame. -/
private def complementFrameDomain (a : ASDGeometry.Complement G) :
    Set (ASDGeometry.Complement G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Subtype.val ⁻¹' frameDomain E a.val

private theorem complementFrameDomain_open (a : ASDGeometry.Complement G) :
    IsOpen (complementFrameDomain E a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (localUnitaryFrame_spec E a.val).1.preimage continuous_subtype_val

private theorem complementFrameDomain_cover :
    (Set.univ : Set (ASDGeometry.Complement G)) ⊆
      ⋃ a, complementFrameDomain E a := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q _
  apply Set.mem_iUnion.mpr
  exact ⟨q, (localUnitaryFrame_spec E q.val).2.1⟩

/-- Pullback transport of the normalized forward frame under exactly the
native differentiability hypothesis used by the connection laws. -/
private theorem restrictedFrame_forward_differentiableAt
    (a q : ASDGeometry.Complement G) (hq : q ∈ complementFrameDomain E a)
    (σ : (x : ASDGeometry.Complement G) → E.Fiber x) :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
    MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q →
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model)
      (fun x => restrictedFrame E a x (σ x)) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  intro hσ
  let e := trivializationAt SU2Model E.AmbientFiber q.val
  letI : MemTrivializationAtlas (e.pullback (FramedLine.complementInclusion G)) :=
    ⟨⟨e, inferInstance, rfl⟩⟩
  have he : q.val ∈ e.baseSet := mem_baseSet_trivializationAt SU2Model E.AmbientFiber q.val
  have hcoord := ((e.pullback (FramedLine.complementInclusion G)).mdifferentiableAt_section_iff
    (IB := 𝓡 4) σ he).mp hσ
  have hlift : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      (fun (x : ASDGeometry.Complement G) => (⟨x.val, σ x⟩ : TotalSpace SU2Model E.AmbientFiber)) q := by
    apply (e.mdifferentiableAt_totalSpace_iff (IB := 𝓡 4)
      (fun (x : ASDGeometry.Complement G) => (⟨x.val, σ x⟩ : TotalSpace SU2Model E.AmbientFiber))
      (e.mem_source.mpr he)).mpr
    exact ⟨(contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp), hcoord⟩
  have hopen : IsOpen ((Bundle.TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber →
      Completion.Ambient d) ⁻¹' frameDomain E a.val) :=
    (localUnitaryFrame_spec E a.val).1.preimage (FiberBundle.continuous_proj SU2Model E.AmbientFiber)
  have hp : (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber) ∈
      (Bundle.TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Completion.Ambient d) ⁻¹'
        frameDomain E a.val := hq
  have hf := ((normalizedFrame_joint_smooth E a.val _ hp).contMDiffAt
    (hopen.mem_nhds hp)).mdifferentiableAt (by simp)
  exact (hf.comp q hlift).snd

/-- The actual local operator satisfies native additivity and the real
Leibniz law for sections differentiable at the point, without a C¹ premise. -/
private theorem localDerivative_isCovariant (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
    IsCovariantDerivativeOn SU2Model (localDerivative E a) (complementFrameDomain E a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  constructor
  · intro σ τ q hσ hτ hq
    have hσ' := restrictedFrame_forward_differentiableAt E a q hq σ hσ
    have hτ' := restrictedFrame_forward_differentiableAt E a q hq τ hτ
    have hsum : (fun x => restrictedFrame E a x ((σ + τ) x)) =
        (fun x => restrictedFrame E a x (σ x)) +
          (fun x => restrictedFrame E a x (τ x)) := by
      funext x
      simp
    ext v
    simp only [localDerivative, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.add_apply]
    rw [hsum, mvfderiv_add hσ' hτ']
    simp
  · intro σ g q hσ hg hq
    have hσ' := restrictedFrame_forward_differentiableAt E a q hq σ hσ
    have hprod : (fun x => restrictedFrame E a x ((g • σ) x)) =
        g • (fun x => restrictedFrame E a x (σ x)) := by
      funext x
      change restrictedFrame E a x (g x • σ x) = g x • restrictedFrame E a x (σ x)
      exact ((restrictedFrame E a x).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).map_smul (g x) (σ x)
    ext v
    simp only [localDerivative, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply]
    rw [hprod, mvfderiv_smul hg hσ']
    have hreal (r : ℝ) (z : SU2Model) :
        (restrictedFrame E a q).symm (r • z) = r • (restrictedFrame E a q).symm z :=
      ((restrictedFrame E a q).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).map_smul r z
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_coe, hreal,
      LinearIsometryEquiv.symm_apply_apply]

/-- A real smooth partition on the actual complement, subordinate to the
actual unitary-frame domains. No compactness of the complement is assumed. -/
private theorem complement_partition_exists :
    ∃ ρ : SmoothPartitionOfUnity (ASDGeometry.Complement G) (𝓡 4)
        (ASDGeometry.Complement G) Set.univ,
      ρ.IsSubordinate (complementFrameDomain E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (ASDGeometry.Complement G) :=
    ChartedSpace.locallyCompactSpace (Model 4) (ASDGeometry.Complement G)
  letI : SigmaCompactSpace (ASDGeometry.Complement G) := inferInstance
  exact SmoothPartitionOfUnity.exists_isSubordinate (𝓡 4) isClosed_univ
    (complementFrameDomain E) (complementFrameDomain_open E)
    (complementFrameDomain_cover E)

private def complementPartition :
    SmoothPartitionOfUnity (ASDGeometry.Complement G) (𝓡 4) (ASDGeometry.Complement G) Set.univ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Classical.choose (complement_partition_exists E)

private theorem complementPartition_subordinate :
    (complementPartition E).IsSubordinate (complementFrameDomain E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Classical.choose_spec (complement_partition_exists E)

/-- Pointwise affine combination in the original tangent-to-fiber CLM. The
partition weights are real and no derivative of the weights is taken. -/
private def globalDerivative
    (σ : (q : ASDGeometry.Complement G) → E.Fiber q)
    (q : ASDGeometry.Complement G) : TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ∑ᶠ a, (complementPartition E) a q • localDerivative E a σ q

private theorem partition_index_domain (q a : ASDGeometry.Complement G)
    (ha : a ∈ (complementPartition E).finsupport q) : q ∈ complementFrameDomain E a := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply complementPartition_subordinate E a
  apply subset_closure
  have h : (complementPartition E) a q ≠ 0 := by
    simpa [SmoothPartitionOfUnity.mem_finsupport, Function.mem_support] using ha
  exact h

private theorem globalDerivative_eq_finite_sum
    (σ : (q : ASDGeometry.Complement G) → E.Fiber q) (q : ASDGeometry.Complement G) :
    globalDerivative E σ q =
      ∑ a ∈ (complementPartition E).finsupport q,
        (complementPartition E) a q • localDerivative E a σ q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  symm
  exact (complementPartition E).sum_finsupport_smul_eq_finsum q
    (fun a _ => localDerivative E a σ q)

/-- At each point only partition indices whose local operators satisfy the
native laws contribute; their real weights sum to one. -/
private theorem globalDerivative_isCovariant :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
    IsCovariantDerivativeOn SU2Model (globalDerivative E) Set.univ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  constructor
  · intro σ τ q hσ hτ hq
    rw [globalDerivative_eq_finite_sum, globalDerivative_eq_finite_sum,
      globalDerivative_eq_finite_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [(localDerivative_isCovariant E a).add hσ hτ (partition_index_domain E q a ha)]
    exact smul_add _ _ _
  · intro σ g q hσ hg hq
    rw [globalDerivative_eq_finite_sum, globalDerivative_eq_finite_sum]
    calc
      ∑ a ∈ (complementPartition E).finsupport q,
          (complementPartition E) a q • localDerivative E a (g • σ) q =
        ∑ a ∈ (complementPartition E).finsupport q,
          (g q • ((complementPartition E) a q • localDerivative E a σ q) +
           (complementPartition E) a q • (mvfderiv (𝓡 4) g q).smulRight (σ q)) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [(localDerivative_isCovariant E a).leibniz hσ hg (partition_index_domain E q a ha)]
            rw [smul_add, smul_comm ((complementPartition E) a q) (g q)
              (localDerivative E a σ q)]
      _ = g q • ∑ a ∈ (complementPartition E).finsupport q,
            (complementPartition E) a q • localDerivative E a σ q +
          (∑ a ∈ (complementPartition E).finsupport q, (complementPartition E) a q) •
            (mvfderiv (𝓡 4) g q).smulRight (σ q) := by
            rw [Finset.sum_add_distrib, Finset.smul_sum]
            congr 1
            exact (Finset.sum_smul (f := fun a => (complementPartition E) a q)
              (s := (complementPartition E).finsupport q)
              (x := (mvfderiv (𝓡 4) g q).smulRight (σ q))).symm
      _ = g q • ∑ a ∈ (complementPartition E).finsupport q,
            (complementPartition E) a q • localDerivative E a σ q +
          (mvfderiv (𝓡 4) g q).smulRight (σ q) := by
            rw [(complementPartition E).sum_finsupport q (Set.mem_univ q), one_smul]

private def globalNativeConnection : E.NativeConnection := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨globalDerivative E, globalDerivative_isCovariant E⟩

run_cmd do let err ← IO.getStderr; err.putStrLn "B65_BOUNDARY:NATIVE_DRAFT_END:NOT_PASS"; err.flush

/-- Transport a fixed real-bilinear Fréchet derivative through the actual
manifold derivative and the canonical target tangent-space equivalence. -/
private theorem mvfderiv_fixed_bilinear
    {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (b : A × B → C) (hb : IsBoundedBilinearMap ℝ b)
    (f : ASDGeometry.Complement G → A) (g : ASDGeometry.Complement G → B)
    (q : ASDGeometry.Complement G)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, A) f q)
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, B) g q)
    (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun x => b (f x, g x)) q v =
      b (f q, mvfderiv (𝓡 4) g q v) +
      b (mvfderiv (𝓡 4) f q v, g q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let p : ASDGeometry.Complement G → A × B := fun x => (f x, g x)
  have hp : MDifferentiableAt (𝓡 4) 𝓘(ℝ, A × B) p q := by
    apply (mdifferentiableAt_prod_module_iff p).2
    exact ⟨by simpa [p, Function.comp_def] using hf, by simpa [p, Function.comp_def] using hg⟩
  have hfst := mvfderiv_comp_apply q
    ((ContinuousLinearMap.fst ℝ A B).differentiableAt.mdifferentiableAt) hp v
  have hsnd := mvfderiv_comp_apply q
    ((ContinuousLinearMap.snd ℝ A B).differentiableAt.mdifferentiableAt) hp v
  have hfst' : (NormedSpace.fromTangentSpace (p q)
      (mfderiv (𝓡 4) 𝓘(ℝ, A × B) p q v)).1 = mvfderiv (𝓡 4) f q v := by
    simpa [p, mvfderiv_eq_fderiv, Function.comp_def, ContinuousLinearMap.comp_apply, fderiv_fst] using hfst.symm
  have hsnd' : (NormedSpace.fromTangentSpace (p q)
      (mfderiv (𝓡 4) 𝓘(ℝ, A × B) p q v)).2 = mvfderiv (𝓡 4) g q v := by
    simpa [p, mvfderiv_eq_fderiv, Function.comp_def, ContinuousLinearMap.comp_apply, fderiv_snd] using hsnd.symm
  have hpvalue : NormedSpace.fromTangentSpace (p q)
      (mfderiv (𝓡 4) 𝓘(ℝ, A × B) p q v) =
      (mvfderiv (𝓡 4) f q v, mvfderiv (𝓡 4) g q v) :=
    Prod.ext hfst' hsnd'
  have hcomp := mvfderiv_comp_apply q ((hb.differentiableAt (p q)).mdifferentiableAt) hp v
  rw [mvfderiv_eq_fderiv, hb.fderiv] at hcomp
  simpa [p, Function.comp_def, ContinuousLinearMap.comp_apply, hpvalue,
    IsBoundedBilinearMap.deriv_apply] using hcomp

/-- Complex scalar multiplication is differentiated as a bounded real-bilinear
map; the complex coefficient is never treated as the real base field. -/
private theorem mvfderiv_complex_smul
    (f : ASDGeometry.Complement G → ℂ) (g : ASDGeometry.Complement G → SU2Model)
    (q : ASDGeometry.Complement G)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f q)
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) g q)
    (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun x => f x • g x) q v =
      f q • mvfderiv (𝓡 4) g q v + (mvfderiv (𝓡 4) f q v) • g q := by
  exact mvfderiv_fixed_bilinear (G := G) (fun p : ℂ × SU2Model => p.1 • p.2)
    (isBoundedBilinearMap_smul (𝕜 := ℝ) (A := ℂ)) f g q hf hg v

private theorem mvfderiv_complex_mul
    (f g : ASDGeometry.Complement G → ℂ) (q : ASDGeometry.Complement G)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f q)
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) g q)
    (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun x => f x * g x) q v =
      f q * mvfderiv (𝓡 4) g q v + mvfderiv (𝓡 4) f q v * g q := by
  exact mvfderiv_fixed_bilinear (G := G) (fun p : ℂ × ℂ => p.1 * p.2)
    (isBoundedBilinearMap_mul (𝕜 := ℝ) (A := ℂ)) f g q hf hg v

/-- The complex Hermitian pairing is differentiated over ℝ, using the
actual inner-product Fréchet derivative and the canonical tangent transport. -/
private theorem mvfderiv_model_inner
    (f g : ASDGeometry.Complement G → SU2Model) (q : ASDGeometry.Complement G)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) f q)
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) g q)
    (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun x => inner ℂ (f x) (g x)) q v =
      inner ℂ (mvfderiv (𝓡 4) f q v) (g q) +
      inner ℂ (f q) (mvfderiv (𝓡 4) g q v) := by
  let p : SU2Model × SU2Model := (f q, g q)
  have hinner := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).inner ℂ
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hderiv : fderiv ℝ (fun t : SU2Model × SU2Model => inner ℂ t.1 t.2) p =
      fderivInnerCLM ℂ p := by
    simpa using hinner.fderiv
  have hbil := mvfderiv_fixed_bilinear (G := G)
    (fun t : SU2Model × SU2Model => inner ℂ t.1 t.2)
    (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := SU2Model)) f g q hf hg v
  calc
    mvfderiv (𝓡 4) (fun x => inner ℂ (f x) (g x)) q v =
        fderiv ℝ (fun t : SU2Model × SU2Model => inner ℂ t.1 t.2) p
          (mvfderiv (𝓡 4) f q v, mvfderiv (𝓡 4) g q v) := by
            rw [hderiv]
            simpa [p, fderivInnerCLM_apply, add_comm] using hbil
    _ = inner ℂ (mvfderiv (𝓡 4) f q v) (g q) +
          inner ℂ (f q) (mvfderiv (𝓡 4) g q v) := by
            rw [hderiv]
            simp [p, fderivInnerCLM_apply, add_comm]

private theorem mvfderiv_model_coord
    (f : ASDGeometry.Complement G → SU2Model) (q : ASDGeometry.Complement G)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) f q)
    (i : Fin 2) (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun x => f x i) q v = mvfderiv (𝓡 4) f q v i := by
  let P := (EuclideanSpace.proj i : SU2Model →L[ℂ] ℂ).restrictScalars ℝ
  have h := mvfderiv_comp_apply q (P.differentiableAt.mdifferentiableAt) hf v
  have hP : fderiv ℝ (fun z : SU2Model => z i) (f q) = P := by
    simpa [P] using P.fderiv (x := f q)
  simpa [P, Function.comp_def, mvfderiv_eq_fderiv, mfderiv_eq_fderiv, mvfderiv,
    ContinuousLinearMap.comp_apply, hP] using h

/-- Standard determinant on the actual fixed rank-two model. -/
private def modelDet (z w : SU2Model) : ℂ := z 0 * w 1 - z 1 * w 0

private theorem mvfderiv_model_det
    (f g : ASDGeometry.Complement G → SU2Model) (q : ASDGeometry.Complement G)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) f q)
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) g q)
    (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun x => modelDet (f x) (g x)) q v =
      modelDet (mvfderiv (𝓡 4) f q v) (g q) +
      modelDet (f q) (mvfderiv (𝓡 4) g q v) := by
  have hf0 : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun x => f x 0) q := by
    exact (((EuclideanSpace.proj 0 : SU2Model →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.mdifferentiableAt).comp q hf
  have hf1 : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun x => f x 1) q := by
    exact (((EuclideanSpace.proj 1 : SU2Model →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.mdifferentiableAt).comp q hf
  have hg0 : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun x => g x 0) q := by
    exact (((EuclideanSpace.proj 0 : SU2Model →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.mdifferentiableAt).comp q hg
  have hg1 : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun x => g x 1) q := by
    exact (((EuclideanSpace.proj 1 : SU2Model →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.mdifferentiableAt).comp q hg
  have hleft : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun x => f x 0 * g x 1) q := hf0.mul hg1
  have hright : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun x => f x 1 * g x 0) q := hf1.mul hg0
  change mvfderiv (𝓡 4) ((fun x => f x 0 * g x 1) - (fun x => f x 1 * g x 0)) q v = _
  rw [mvfderiv_sub hleft hright]
  simp only [ContinuousLinearMap.sub_apply]
  rw [mvfderiv_complex_mul _ _ q hf0 hg1, mvfderiv_complex_mul _ _ q hf1 hg0]
  simp only [mvfderiv_model_coord _ q hf, mvfderiv_model_coord _ q hg, modelDet]
  ring

/-- The original fiber pairing is literally the standard model pairing under
the restricted actual unitary frame, at every point. -/
private theorem restrictedFrame_inner (a q : ASDGeometry.Complement G)
    (v w : E.Fiber q) :
    E.Hermitian q v w = inner ℂ (restrictedFrame E a q v) (restrictedFrame E a q w) := by
  exact ((restrictedFrame E a q).inner_map_map v w).symm

private theorem restrictedFrame_determinant (a q : ASDGeometry.Complement G)
    (v w : E.Fiber q) :
    E.Determinant q v w = modelDet (restrictedFrame E a q v) (restrictedFrame E a q w) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h := normalizedFrame_determinant E a.val q.val
    (restrictedFrame E a q v) (restrictedFrame E a q w)
  have hv : (normalizedFrame E a.val q.val).symm (restrictedFrame E a q v) = v :=
    (normalizedFrame E a.val q.val).symm_apply_apply v
  have hw : (normalizedFrame E a.val q.val).symm (restrictedFrame E a q w) = w :=
    (normalizedFrame E a.val q.val).symm_apply_apply w
  rw [hv, hw] at h
  exact h

private theorem localDerivative_complexLeibniz
    (a q : ASDGeometry.Complement G) (hq : q ∈ complementFrameDomain E a)
    (f : ASDGeometry.Complement G → ℂ) (σ : (x : ASDGeometry.Complement G) → E.Fiber x)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f q)
    (hσ : letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q)
    (v : TangentSpace (𝓡 4) q) :
    localDerivative E a (fun x => f x • σ x) q v =
      f q • localDerivative E a σ q v + (mvfderiv (𝓡 4) f q v) • σ q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  have hF := restrictedFrame_forward_differentiableAt E a q hq σ hσ
  have hprod : (fun x => restrictedFrame E a x (f x • σ x)) =
      (fun x => f x • restrictedFrame E a x (σ x)) := by
    funext x
    exact (restrictedFrame E a x).map_smul (f x) (σ x)
  have h := mvfderiv_complex_smul f (fun x => restrictedFrame E a x (σ x)) q hf hF v
  simp only [localDerivative, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [hprod, h]
  simp

private theorem localDerivative_hermitian
    (a q : ASDGeometry.Complement G) (hq : q ∈ complementFrameDomain E a)
    (σ τ : (x : ASDGeometry.Complement G) → E.Fiber x)
    (hσ : letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q)
    (hτ : letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
        (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model E.Fiber)) q)
    (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun x => E.Hermitian x (σ x) (τ x)) q v =
      E.Hermitian q (localDerivative E a σ q v) (τ q) +
      E.Hermitian q (σ q) (localDerivative E a τ q v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  have hs := restrictedFrame_forward_differentiableAt E a q hq σ hσ
  have ht := restrictedFrame_forward_differentiableAt E a q hq τ hτ
  have heq : (fun x => E.Hermitian x (σ x) (τ x)) =
      (fun x => inner ℂ (restrictedFrame E a x (σ x)) (restrictedFrame E a x (τ x))) := by
    funext x
    exact restrictedFrame_inner E a x (σ x) (τ x)
  rw [heq, mvfderiv_model_inner _ _ q hs ht v]
  simp only [localDerivative, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [restrictedFrame_inner E a q, restrictedFrame_inner E a q]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_coe, LinearIsometryEquiv.apply_symm_apply]

private theorem localDerivative_determinant
    (a q : ASDGeometry.Complement G) (hq : q ∈ complementFrameDomain E a)
    (σ τ : (x : ASDGeometry.Complement G) → E.Fiber x)
    (hσ : letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q)
    (hτ : letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
        (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model E.Fiber)) q)
    (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun x => E.Determinant x (σ x) (τ x)) q v =
      E.Determinant q (localDerivative E a σ q v) (τ q) +
      E.Determinant q (σ q) (localDerivative E a τ q v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  have hs := restrictedFrame_forward_differentiableAt E a q hq σ hσ
  have ht := restrictedFrame_forward_differentiableAt E a q hq τ hτ
  have heq : (fun x => E.Determinant x (σ x) (τ x)) =
      (fun x => modelDet (restrictedFrame E a x (σ x)) (restrictedFrame E a x (τ x))) := by
    funext x
    exact restrictedFrame_determinant E a x (σ x) (τ x)
  rw [heq, mvfderiv_model_det _ _ q hs ht v]
  simp only [localDerivative, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [restrictedFrame_determinant E a q, restrictedFrame_determinant E a q]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_coe, LinearIsometryEquiv.apply_symm_apply]

private theorem determinant_real_smul_left (q : ASDGeometry.Complement G)
    (r : ℝ) (x y : E.Fiber q) : E.Determinant q (r • x) y = r • E.Determinant q x y := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), FramedSU2Bundle.Determinant,
    determinant_pair_smul_left]
  simp [FramedSU2Bundle.Determinant, RCLike.real_smul_eq_coe_smul]

private theorem determinant_real_smul_right (q : ASDGeometry.Complement G)
    (r : ℝ) (x y : E.Fiber q) : E.Determinant q x (r • y) = r • E.Determinant q x y := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), FramedSU2Bundle.Determinant,
    determinant_pair_smul_right]
  simp [FramedSU2Bundle.Determinant, RCLike.real_smul_eq_coe_smul]

private theorem determinant_add_left (q : ASDGeometry.Complement G)
    (x y z : E.Fiber q) : E.Determinant q (x + y) z = E.Determinant q x z + E.Determinant q y z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact determinant_pair_add_left E q.val x y z

private theorem determinant_add_right (q : ASDGeometry.Complement G)
    (x y z : E.Fiber q) : E.Determinant q x (y + z) = E.Determinant q x y + E.Determinant q x z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact determinant_pair_add_right E q.val x y z

private theorem globalDerivative_complexLeibniz
    (q : ASDGeometry.Complement G) (f : ASDGeometry.Complement G → ℂ)
    (σ : (x : ASDGeometry.Complement G) → E.Fiber x)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f q)
    (hσ : letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q)
    (v : TangentSpace (𝓡 4) q) :
    globalDerivative E (fun x => f x • σ x) q v =
      f q • globalDerivative E σ q v + (mvfderiv (𝓡 4) f q v) • σ q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  rw [globalDerivative_eq_finite_sum, globalDerivative_eq_finite_sum]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  calc
    ∑ a ∈ (complementPartition E).finsupport q,
      (complementPartition E) a q • localDerivative E a (fun x => f x • σ x) q v =
      ∑ a ∈ (complementPartition E).finsupport q,
      (complementPartition E) a q •
        (f q • localDerivative E a σ q v + (mvfderiv (𝓡 4) f q v) • σ q) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [localDerivative_complexLeibniz E a q (partition_index_domain E q a ha) f σ hf hσ v]
    _ = f q • (∑ a ∈ (complementPartition E).finsupport q,
          (complementPartition E) a q • localDerivative E a σ q v) +
        (∑ a ∈ (complementPartition E).finsupport q, (complementPartition E) a q) •
          ((mvfderiv (𝓡 4) f q v) • σ q) := by
          simp only [smul_add, Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro a ha
          exact smul_comm _ _ _
    _ = f q • (∑ a ∈ (complementPartition E).finsupport q,
          (complementPartition E) a q • localDerivative E a σ q v) +
          (mvfderiv (𝓡 4) f q v) • σ q := by
          rw [(complementPartition E).sum_finsupport q (Set.mem_univ q), one_smul]

private theorem determinant_sum_left {ι : Type*} (q : ASDGeometry.Complement G)
    (S : Finset ι) (u : ι → E.Fiber q) (z : E.Fiber q) :
    E.Determinant q (∑ i ∈ S, u i) z = ∑ i ∈ S, E.Determinant q (u i) z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simpa using (determinant_real_smul_left E q 0 z z)
  | @insert i S hi ih => simp [hi, determinant_add_left, ih]

private theorem determinant_sum_right {ι : Type*} (q : ASDGeometry.Complement G)
    (S : Finset ι) (u : ι → E.Fiber q) (z : E.Fiber q) :
    E.Determinant q z (∑ i ∈ S, u i) = ∑ i ∈ S, E.Determinant q z (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simpa using (determinant_real_smul_right E q 0 z z)
  | @insert i S hi ih => simp [hi, determinant_add_right, ih]

private theorem globalDerivative_hermitian
    (q : ASDGeometry.Complement G) (σ τ : (x : ASDGeometry.Complement G) → E.Fiber x)
    (hσ : letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q)
    (hτ : letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
        (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model E.Fiber)) q)
    (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun x => E.Hermitian x (σ x) (τ x)) q v =
      E.Hermitian q (globalDerivative E σ q v) (τ q) +
      E.Hermitian q (σ q) (globalDerivative E τ q v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  letI : IsScalarTower ℝ ℂ (E.Fiber q) := E.scalarTower q
  have hreal (r : ℝ) (x : E.Fiber q) : (r : ℂ) • x = r • x := by
    simpa using (IsScalarTower.algebraMap_smul ℂ r x)
  let D := mvfderiv (𝓡 4) (fun x => E.Hermitian x (σ x) (τ x)) q v
  have hsum : D = ∑ a ∈ (complementPartition E).finsupport q,
      (complementPartition E) a q • D := by
    rw [← Finset.sum_smul, (complementPartition E).sum_finsupport q (Set.mem_univ q), one_smul]
  rw [globalDerivative_eq_finite_sum, globalDerivative_eq_finite_sum]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  change D = _
  rw [hsum]
  calc
    ∑ a ∈ (complementPartition E).finsupport q, (complementPartition E) a q • D =
        ∑ a ∈ (complementPartition E).finsupport q, (complementPartition E) a q •
          (E.Hermitian q (localDerivative E a σ q v) (τ q) +
           E.Hermitian q (σ q) (localDerivative E a τ q v)) := by
            apply Finset.sum_congr rfl
            intro a ha
            dsimp only [D]
            rw [localDerivative_hermitian E a q (partition_index_domain E q a ha) σ τ hσ hτ v]
    _ = E.Hermitian q (∑ a ∈ (complementPartition E).finsupport q,
          (complementPartition E) a q • localDerivative E a σ q v) (τ q) +
        E.Hermitian q (σ q) (∑ a ∈ (complementPartition E).finsupport q,
          (complementPartition E) a q • localDerivative E a τ q v) := by
            simp only [FramedSU2Bundle.Hermitian, sum_inner, inner_sum, smul_add,
              Finset.sum_add_distrib]
            congr 1
            · apply Finset.sum_congr rfl
              intro i hi
              let r : ℝ := (complementPartition E) i q
              let x : E.Fiber q := localDerivative E i σ q v
              let y : E.Fiber q := τ q
              change r • E.Hermitian q x y = E.Hermitian q (r • x) y
              rw [restrictedFrame_inner E q q x y, restrictedFrame_inner E q q (r • x) y]
              have hmap : restrictedFrame E q q (r • x) = r • restrictedFrame E q q x :=
                ((restrictedFrame E q q).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).map_smul r x
              rw [hmap]
              simpa [RCLike.real_smul_eq_coe_smul] using
                (inner_smul_real_left (𝕜 := ℂ) (restrictedFrame E q q x)
                  (restrictedFrame E q q y) r).symm
            · apply Finset.sum_congr rfl
              intro i hi
              let r : ℝ := (complementPartition E) i q
              let x : E.Fiber q := σ q
              let y : E.Fiber q := localDerivative E i τ q v
              change r • E.Hermitian q x y = E.Hermitian q x (r • y)
              rw [restrictedFrame_inner E q q x y, restrictedFrame_inner E q q x (r • y)]
              have hmap : restrictedFrame E q q (r • y) = r • restrictedFrame E q q y :=
                ((restrictedFrame E q q).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).map_smul r y
              rw [hmap]
              simpa [RCLike.real_smul_eq_coe_smul] using
                (inner_smul_real_right (𝕜 := ℂ) (restrictedFrame E q q x)
                  (restrictedFrame E q q y) r).symm

private theorem globalDerivative_determinant
    (q : ASDGeometry.Complement G) (σ τ : (x : ASDGeometry.Complement G) → E.Fiber x)
    (hσ : letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q)
    (hτ : letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
        (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model E.Fiber)) q)
    (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun x => E.Determinant x (σ x) (τ x)) q v =
      E.Determinant q (globalDerivative E σ q v) (τ q) +
      E.Determinant q (σ q) (globalDerivative E τ q v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  let D := mvfderiv (𝓡 4) (fun x => E.Determinant x (σ x) (τ x)) q v
  have hsum : D = ∑ a ∈ (complementPartition E).finsupport q,
      (complementPartition E) a q • D := by
    rw [← Finset.sum_smul, (complementPartition E).sum_finsupport q (Set.mem_univ q), one_smul]
  rw [globalDerivative_eq_finite_sum, globalDerivative_eq_finite_sum]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  change D = _
  rw [hsum]
  calc
    ∑ a ∈ (complementPartition E).finsupport q, (complementPartition E) a q • D =
        ∑ a ∈ (complementPartition E).finsupport q, (complementPartition E) a q •
          (E.Determinant q (localDerivative E a σ q v) (τ q) +
           E.Determinant q (σ q) (localDerivative E a τ q v)) := by
            apply Finset.sum_congr rfl
            intro a ha
            dsimp only [D]
            rw [localDerivative_determinant E a q (partition_index_domain E q a ha) σ τ hσ hτ v]
    _ = E.Determinant q (∑ a ∈ (complementPartition E).finsupport q,
          (complementPartition E) a q • localDerivative E a σ q v) (τ q) +
        E.Determinant q (σ q) (∑ a ∈ (complementPartition E).finsupport q,
          (complementPartition E) a q • localDerivative E a τ q v) := by
            simp [determinant_sum_left, determinant_sum_right, determinant_real_smul_left,
              determinant_real_smul_right, smul_add, Finset.sum_add_distrib]

/-- Smoothness of actual pullback sections in the normalized forward frame. -/
private theorem restrictedFrame_forward_smoothAt
    (a q : ASDGeometry.Complement G) (hq : q ∈ complementFrameDomain E a)
    (σ : (x : ASDGeometry.Complement G) → E.Fiber x)
    (hσ : letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun x => restrictedFrame E a x (σ x)) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  let e := trivializationAt SU2Model E.AmbientFiber q.val
  letI : MemTrivializationAtlas (e.pullback (FramedLine.complementInclusion G)) :=
    ⟨⟨e, inferInstance, rfl⟩⟩
  have he : q.val ∈ e.baseSet := mem_baseSet_trivializationAt SU2Model E.AmbientFiber q.val
  have hcoord := ((e.pullback (FramedLine.complementInclusion G)).contMDiffAt_section_iff
    (IB := 𝓡 4) he).mp hσ
  have hlift : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun (x : ASDGeometry.Complement G) => (⟨x.val, σ x⟩ : TotalSpace SU2Model E.AmbientFiber)) q := by
    apply (e.contMDiffAt_iff (e.mem_source.mpr he)).mpr
    exact ⟨contMDiff_subtype_val.contMDiffAt, hcoord⟩
  have hopen : IsOpen ((Bundle.TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber →
      Completion.Ambient d) ⁻¹' frameDomain E a.val) :=
    (localUnitaryFrame_spec E a.val).1.preimage (FiberBundle.continuous_proj SU2Model E.AmbientFiber)
  have hp : (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber) ∈
      (Bundle.TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Completion.Ambient d) ⁻¹'
        frameDomain E a.val := hq
  have hf := (normalizedFrame_joint_smooth E a.val _ hp).contMDiffAt (hopen.mem_nhds hp)
  exact (hf.comp q hlift).snd

/-- The inverse normalized frame maps a smooth model-valued function into a
smooth section of the actual pullback bundle. -/
private theorem restrictedFrame_inverse_smoothAt
    (a q : ASDGeometry.Complement G) (hq : q ∈ complementFrameDomain E a)
    (z : ASDGeometry.Complement G → SU2Model)
    (hz : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ z q) :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, (restrictedFrame E a x).symm (z x)⟩ : TotalSpace SU2Model E.Fiber)) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  let e := trivializationAt SU2Model E.AmbientFiber q.val
  letI : MemTrivializationAtlas (e.pullback (FramedLine.complementInclusion G)) :=
    ⟨⟨e, inferInstance, rfl⟩⟩
  have he : q.val ∈ e.baseSet := mem_baseSet_trivializationAt SU2Model E.AmbientFiber q.val
  have hp : (q.val, z q) ∈ frameDomain E a.val ×ˢ (Set.univ : Set SU2Model) :=
    ⟨hq, Set.mem_univ _⟩
  have hopen : IsOpen (frameDomain E a.val ×ˢ (Set.univ : Set SU2Model)) :=
    (localUnitaryFrame_spec E a.val).1.prod isOpen_univ
  have hinv := (normalizedFrame_inverse_joint_smooth E a.val _ hp).contMDiffAt
    (hopen.mem_nhds hp)
  have hambient := hinv.comp q (contMDiff_subtype_val.contMDiffAt.prodMk hz)
  have hemap : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ e
      (⟨q.val, (normalizedFrame E a.val q.val).symm (z q)⟩ : TotalSpace SU2Model E.AmbientFiber) :=
    (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ (e.mem_source.mpr he)).contMDiffAt
      (e.open_source.mem_nhds (e.mem_source.mpr he))
  have hcoord := (hemap.comp q hambient).snd
  apply ((e.pullback (FramedLine.complementInclusion G)).contMDiffAt_section_iff
    (IB := 𝓡 4) he).mpr
  simpa [restrictedFrame] using! hcoord

/-- Local derivative smoothness in the original tangent-to-fiber Hom chart.
The target of this statement is a fixed CLM space, not a dependent fiber. -/
private theorem localDerivative_coordinates_smoothAt
    (a q : ASDGeometry.Complement G) (hq : q ∈ complementFrameDomain E a)
    (σ : (x : ASDGeometry.Complement G) → E.Fiber x)
    (hσ : letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber))) :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
    ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4 →L[ℝ] SU2Model) ∞
      (fun x => ContinuousLinearMap.inCoordinates (Model 4) (TangentSpace (𝓡 4))
        SU2Model E.Fiber q x q x (localDerivative E a σ x)) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  let U := complementFrameDomain E a
  have hU : IsOpen U := complementFrameDomain_open E a
  let F : ASDGeometry.Complement G → SU2Model := fun x => restrictedFrame E a x (σ x)
  have hF : ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ F U := by
    intro x hx
    exact (restrictedFrame_forward_smoothAt E a x hx σ hσ.contMDiffAt).contMDiffWithinAt
  have hder := LocalTangentCalculus.local_mvfderiv_evaluation_contMDiffOn U hU F hF
  apply contMDiffAt_clm_apply_iff.mpr
  intro w
  let et := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := ASDGeometry.Complement G)) q
  let ef := trivializationAt SU2Model E.Fiber q
  have hqt : q ∈ et.baseSet := mem_baseSet_trivializationAt _ _ q
  have hqf : q ∈ ef.baseSet := mem_baseSet_trivializationAt _ _ q
  have he : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, Model 4)) (𝓡 4).tangent ∞
      et.toOpenPartialHomeomorph.symm (q, w) :=
    (et.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)).contMDiffAt
      (et.open_target.mem_nhds (et.mem_target.mpr hqt))
  have hframe := he.comp q (contMDiffAt_id.prodMk (contMDiffAt_const (c := w)))
  have hframe' : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, et.symmL ℝ x w⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
    apply hframe.congr_of_eventuallyEq
    filter_upwards [et.open_baseSet.mem_nhds hqt] with x hx
    rw [et.symmL_apply hx]
    simpa only [Function.comp_apply, id_eq] using et.mk_symm hx w
  have hmem : (⟨q, et.symmL ℝ q w⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G)) ∈
      (π (Model 4) (TangentSpace (𝓡 4))) ⁻¹' U := hq
  have hopen : IsOpen ((π (Model 4) (TangentSpace (𝓡 4))) ⁻¹' U) :=
    hU.preimage (FiberBundle.continuous_proj (Model 4) (TangentSpace (𝓡 4)))
  have hmodel := ((hder _ hmem).contMDiffAt (hopen.mem_nhds hmem)).comp q hframe'
  have hsection := restrictedFrame_inverse_smoothAt E a q hq
    (fun x => mvfderiv (𝓡 4) F x (et.symmL ℝ x w)) hmodel
  have hcoord := (ef.contMDiffAt_section_iff (IB := 𝓡 4) hqf).mp hsection
  apply hcoord.congr_of_eventuallyEq
  filter_upwards [et.open_baseSet.mem_nhds hqt, ef.open_baseSet.mem_nhds hqf] with x hxt hxf
  have hxf' : (FramedLine.complementInclusion G) x ∈
      (trivializationAt SU2Model E.AmbientFiber ((FramedLine.complementInclusion G) q)).baseSet := hxf
  simp [ContinuousLinearMap.inCoordinates, localDerivative, F, et, ef, hxt, hxf, hxf',
    Bundle.Trivialization.linearMapAt_apply]

run_cmd do let err ← IO.getStderr; err.putStrLn "B65_BOUNDARY:LOCAL_HOM_DRAFT_END:NOT_PASS"; err.flush

/-- The locally finite affine sum is proved smooth after applying the
original Hom trivialization, where every summand has the same fixed codomain. -/
private theorem globalNativeConnection_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold; letI := originalFiberSmooth E
    CovariantDerivative.ContMDiffCovariantDerivative (globalNativeConnection E) ∞ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  constructor
  constructor
  intro σ hσ
  have hσ' : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) := by
    simpa [contMDiffOn_univ] using hσ
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_section]
  change ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4 →L[ℝ] SU2Model) ∞
    (fun x => ContinuousLinearMap.inCoordinates (Model 4) (TangentSpace (𝓡 4))
      SU2Model E.Fiber q x q x (globalDerivative E σ x)) q
  let coord := fun a x => ContinuousLinearMap.inCoordinates (Model 4) (TangentSpace (𝓡 4))
    SU2Model E.Fiber q x q x (localDerivative E a σ x)
  have hsum := (complementPartition E).contMDiffAt_finsum (x₀ := q) (g := coord)
    (fun a ha => localDerivative_coordinates_smoothAt E a q
      (complementPartition_subordinate E a ha) σ hσ')
  apply hsum.congr_of_eventuallyEq
  filter_upwards with x
  rw [globalDerivative_eq_finite_sum]
  rw [← (complementPartition E).sum_finsupport_smul_eq_finsum x coord]
  ext w
  simp [coord, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Finset.sum_apply, map_sum, map_smul]

private def globalSmoothConnection : E.SmoothConnection := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨globalNativeConnection E, globalNativeConnection_smooth E⟩

private theorem globalSmoothConnection_complexLeibniz :
    ASDConfiguration.ComplexLeibniz E (globalSmoothConnection E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  intro f σ hf hσ q v
  have hf' : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f q :=
    hf.contMDiffAt.mdifferentiableAt (by simp)
  have hσ' : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q := by
    exact (show ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) from hσ).contMDiffAt.mdifferentiableAt (by simp)
  exact globalDerivative_complexLeibniz E q f σ hf' hσ' v

private theorem globalSmoothConnection_hermitian :
    ASDConfiguration.HermitianCompatible E (globalSmoothConnection E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  intro σ τ hσ hτ q v
  have hσ' : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q := by
    exact (show ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) from hσ).contMDiffAt.mdifferentiableAt (by simp)
  have hτ' : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model E.Fiber)) q := by
    exact (show ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model E.Fiber)) from hτ).contMDiffAt.mdifferentiableAt (by simp)
  exact globalDerivative_hermitian E q σ τ hσ' hτ' v

private theorem globalSmoothConnection_determinant :
    ASDConfiguration.DeterminantCompatible E (globalSmoothConnection E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  intro σ τ hσ hτ q v
  have hσ' : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) q := by
    exact (show ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) from hσ).contMDiffAt.mdifferentiableAt (by simp)
  have hτ' : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model E.Fiber)) q := by
    exact (show ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace SU2Model E.Fiber)) from hτ).contMDiffAt.mdifferentiableAt (by simp)
  exact globalDerivative_determinant E q σ τ hσ' hτ' v

/-- Actual existence for every original framed bundle, with no supplied
reference connection. -/
theorem smoothReferenceExistenceGoal : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), ASDConfiguration.SmoothReferenceExistenceGoal E := by
  intro K d G E
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨⟨globalSmoothConnection E, globalSmoothConnection_complexLeibniz E,
    globalSmoothConnection_hermitian E, globalSmoothConnection_determinant E⟩⟩

/-- Genuine original connection data selected from the proved existence goal. -/
noncomputable def smoothReference : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), ASDConfiguration.SmoothSU2Connection E := by
  intro K d G E
  exact Classical.choice (smoothReferenceExistenceGoal E)

theorem smoothReference_full_value : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G), smoothReference E = Classical.choice (smoothReferenceExistenceGoal E) := by
  intro K d G E
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B65_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush

end KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
