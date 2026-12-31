import KnotHolonomy.ProofExecution20261113.S4NativeClifford
import KnotHolonomy.ProofExecution20261113.S4ProjectorFrames
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! Draft: literal projector fibers, native bundle instances, and chiral Clifford action.
All declarations await strict validation; no connection or Dirac operator is claimed. -/
noncomputable section
open Set Function Bundle Manifold Topology Filter
open scoped Manifold Matrix ComplexConjugate ContDiff Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_SPIN_BUNDLE:BEGIN:NOT_PASS"; err.flush

abbrev S4 := S4NativeClifford.S4
abbrev H4 := S4ProjectorFrames.H4
abbrev Mat4 := S4ProjectorFrames.Mat4
abbrev Tangent (p : S4) := TangentSpace (𝓡 4) p
abbrev act := S4ProjectorFrames.pact

def Plus (p : S4) := {z : H4 // act (S4AmbientClifford.Pplus p) z = z}
def Minus (p : S4) := {z : H4 // act (S4AmbientClifford.Pminus p) z = z}
def PlusTotal := {q : S4 × H4 // act (S4AmbientClifford.Pplus q.1) q.2 = q.2}
def MinusTotal := {q : S4 × H4 // act (S4AmbientClifford.Pminus q.1) q.2 = q.2}

private theorem act_mul (A B : Mat4) (z : H4) :
    act (A * B) z = act A (act B z) := by
  simp only [act, S4ProjectorFrames.pact, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

def cliffordPlus (p : S4) (v : Tangent p) (z : Plus p) : Minus p :=
  ⟨act (S4NativeClifford.nativeClifford p v) z.1, by
    have h := (S4NativeClifford.native_clifford_contract.2.1 p v v).2.2.2.1
    rw [← act_mul, h, act_mul, z.2]⟩

def cliffordMinus (p : S4) (v : Tangent p) (z : Minus p) : Plus p :=
  ⟨act (S4NativeClifford.nativeClifford p v) z.1, by
    have h := (S4NativeClifford.native_clifford_contract.2.1 p v v).2.2.2.2
    rw [← act_mul, h, act_mul, z.2]⟩

theorem clifford_values (p : S4) (v : Tangent p) :
    (∀ z : Plus p, (cliffordPlus p v z).1 = act (S4NativeClifford.nativeClifford p v) z.1) ∧
    (∀ z : Minus p, (cliffordMinus p v z).1 = act (S4NativeClifford.nativeClifford p v) z.1) := by
  exact ⟨fun _ => rfl, fun _ => rfl⟩


abbrev H2 := S4ProjectorFrames.H2
abbrev Mat42 := S4ProjectorFrames.Mat42

local instance : ChartedSpace Mat42 Mat42 := chartedSpaceSelf Mat42
local instance : ChartedSpace S4ProjectorFrames.M2 S4ProjectorFrames.M2 := chartedSpaceSelf S4ProjectorFrames.M2

def frameForward (F : Mat42) (z : H2) : H4 := S4ProjectorFrames.act F z
def frameBackward (F : Mat42) (y : H4) : H2 :=
  WithLp.toLp 2 (Fᴴ *ᵥ WithLp.ofLp y)

/-- Algebraic inverse on the literal projector fiber; topology is a separate obligation. -/
theorem frame_inverse (F : Mat42) (P : Mat4)
    (hleft : Fᴴ * F = 1) (hright : F * Fᴴ = P) :
    (∀ z : H2, frameBackward F (frameForward F z) = z) ∧
    (∀ y : H4, act P y = y → frameForward F (frameBackward F y) = y) ∧
    (∀ z : H2, act P (frameForward F z) = frameForward F z) := by
  constructor
  · intro z
    simp [frameBackward, frameForward, S4ProjectorFrames.act,
      Matrix.mulVec_mulVec, hleft]
  constructor
  · intro y hy
    simpa [frameBackward, frameForward, S4ProjectorFrames.act, act,
      S4ProjectorFrames.pact, Matrix.mulVec_mulVec, hright] using hy
  · intro z
    have hp : P * F = F := by
      rw [← hright, Matrix.mul_assoc, hleft, Matrix.mul_one]
    simp [frameForward, S4ProjectorFrames.act, act, S4ProjectorFrames.pact,
      Matrix.mulVec_mulVec, hp]

/-- The topology is the inherited topology of the actual subset of S4 × C⁴. -/
abbrev ProjectorTotal (P : S4 → Mat4) :=
  {q : S4 × H4 // act (P q.1) q.2 = q.2}

def projectorBase (P : S4 → Mat4) (q : ProjectorTotal P) : S4 := q.1.1

def chartForward (P : S4 → Mat4) (F : S4 → Mat42)
    (q : ProjectorTotal P) : S4 × H2 :=
  (q.1.1, frameBackward (F q.1.1) q.1.2)

def chartBackward (P : S4 → Mat4) (F : S4 → Mat42) (U : Set S4)
    (hf : ∀ p ∈ U, (F p)ᴴ * F p = 1 ∧ F p * (F p)ᴴ = P p)
    (q : S4 × H2) : ProjectorTotal P := by
  classical
  exact if h : q.1 ∈ U then
    ⟨(q.1, frameForward (F q.1) q.2), (frame_inverse (F q.1) (P q.1)
      (hf q.1 h).1 (hf q.1 h).2).2.2 q.2⟩
  else ⟨(q.1, 0), by simp [act, S4ProjectorFrames.pact]⟩

/-- Continuity of literal finite matrix actions, with the PiLp topologies. -/
private theorem frameForward_continuousOn {X : Type*} [TopologicalSpace X]
    {s : Set X} {f : X → Mat42} {z : X → H2}
    (hf : ContinuousOn f s) (hz : ContinuousOn z s) :
    ContinuousOn (fun x => frameForward (f x) (z x)) s := by
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.2
  intro i
  simp only [frameForward, S4ProjectorFrames.act, Matrix.mulVec, dotProduct]
  fun_prop

private theorem frameBackward_continuousOn {X : Type*} [TopologicalSpace X]
    {s : Set X} {f : X → Mat42} {z : X → H4}
    (hf : ContinuousOn f s) (hz : ContinuousOn z s) :
    ContinuousOn (fun x => frameBackward (f x) (z x)) s := by
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.2
  intro i
  simp only [frameBackward, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  fun_prop

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_SPIN_BUNDLE:FRAME_ACTIONS:NOT_PASS"; err.flush

/-- Literal total-space trivialization; no abstract bundle-existence assumption. -/
def projectorTrivialization (P : S4 → Mat4) (F : S4 → Mat42) (U : Set S4)
    (hU : IsOpen U) (hF : ContinuousOn F U)
    (hf : ∀ p ∈ U, (F p)ᴴ * F p = 1 ∧ F p * (F p)ᴴ = P p) :
    Bundle.Trivialization H2 (projectorBase P) where
  toFun := chartForward P F
  invFun := chartBackward P F U hf
  source := projectorBase P ⁻¹' U
  target := U ×ˢ Set.univ
  map_source' := by intro q hq; exact ⟨hq, Set.mem_univ _⟩
  map_target' := by
    intro q hq
    simpa [chartBackward, projectorBase, hq.1] using hq.1
  left_inv' := by
    intro q hq
    change q.1.1 ∈ U at hq
    have hp : (chartForward P F q).1 ∈ U := hq
    have hb : chartBackward P F U hf (chartForward P F q) =
        (⟨(q.1.1, frameForward (F q.1.1)
          (frameBackward (F q.1.1) q.1.2)),
          (frame_inverse (F q.1.1) (P q.1.1)
            (hf _ hq).1 (hf _ hq).2).2.2 _⟩ : ProjectorTotal P) := by
      unfold chartBackward
      rw [dif_pos hp] <;> rfl
    rw [hb]
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact (frame_inverse (F q.1.1) (P q.1.1)
        (hf _ hq).1 (hf _ hq).2).2.1 q.1.2 q.2
  right_inv' := by
    intro q hq
    rcases q with ⟨p, z⟩
    have hp : p ∈ U := hq.1
    have hb : chartBackward P F U hf (p, z) =
        (⟨(p, frameForward (F p) z),
          (frame_inverse (F p) (P p)
            (hf _ hp).1 (hf _ hp).2).2.2 z⟩ : ProjectorTotal P) := by
      unfold chartBackward
      rw [dif_pos hp] <;> rfl
    rw [hb]
    apply Prod.ext
    · rfl
    · exact (frame_inverse (F p) (P p) (hf _ hp).1 (hf _ hp).2).1 z
  continuousOn_toFun := by
    apply ContinuousOn.prodMk
    · exact (continuous_fst.comp continuous_subtype_val).continuousOn
    · apply frameBackward_continuousOn
      · exact hF.comp (continuous_fst.comp continuous_subtype_val).continuousOn (by intro x hx; exact hx)
      · exact (continuous_snd.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    have hcont : ContinuousOn (fun q : S4 × H2 =>
        (q.1, frameForward (F q.1) q.2)) (U ×ˢ Set.univ) := by
      apply ContinuousOn.prodMk continuous_fst.continuousOn
      apply frameForward_continuousOn
      · exact hF.comp continuous_fst.continuousOn (by intro q hq; exact hq.1)
      · exact continuous_snd.continuousOn
    apply hcont.congr
    intro q hq
    simp [chartBackward, hq.1]
  open_source := hU.preimage (continuous_fst.comp continuous_subtype_val)
  open_target := hU.prod isOpen_univ
  baseSet := U
  open_baseSet := hU
  source_eq := rfl
  target_eq := rfl
  proj_toFun := by intros; rfl

private theorem UN_open : IsOpen S4ProjectorFrames.UN := by
  apply isOpen_lt continuous_const
  exact (PiLp.continuous_apply 2 _ (0 : Fin 5)).comp continuous_subtype_val

private theorem US_open : IsOpen S4ProjectorFrames.US := by
  apply isOpen_lt _ continuous_const
  exact (PiLp.continuous_apply 2 _ (0 : Fin 5)).comp continuous_subtype_val

/-- These are the four actual north/south charts on the literal projector subspaces. -/
def plusNorth : Bundle.Trivialization H2 (projectorBase S4AmbientClifford.Pplus) :=
  projectorTrivialization _ S4ProjectorFrames.FNplus S4ProjectorFrames.UN UN_open
    S4ProjectorFrames.frame_transition_smoothness.1.continuousOn
    (by intro p hp; exact ⟨(S4ProjectorFrames.frame_identities.1 p hp).1,
      (S4ProjectorFrames.frame_identities.1 p hp).2.1⟩)

def minusNorth : Bundle.Trivialization H2 (projectorBase S4AmbientClifford.Pminus) :=
  projectorTrivialization _ S4ProjectorFrames.FNminus S4ProjectorFrames.UN UN_open
    S4ProjectorFrames.frame_transition_smoothness.2.1.continuousOn
    (by intro p hp; exact ⟨(S4ProjectorFrames.frame_identities.1 p hp).2.2.2.1,
      (S4ProjectorFrames.frame_identities.1 p hp).2.2.2.2.1⟩)

def plusSouth : Bundle.Trivialization H2 (projectorBase S4AmbientClifford.Pplus) :=
  projectorTrivialization _ S4ProjectorFrames.FSplus S4ProjectorFrames.US US_open
    S4ProjectorFrames.frame_transition_smoothness.2.2.1.continuousOn
    (by intro p hp; exact ⟨(S4ProjectorFrames.frame_identities.2 p hp).1,
      (S4ProjectorFrames.frame_identities.2 p hp).2.1⟩)

def minusSouth : Bundle.Trivialization H2 (projectorBase S4AmbientClifford.Pminus) :=
  projectorTrivialization _ S4ProjectorFrames.FSminus S4ProjectorFrames.US US_open
    S4ProjectorFrames.frame_transition_smoothness.2.2.2.1.continuousOn
    (by intro p hp; exact ⟨(S4ProjectorFrames.frame_identities.2 p hp).2.2.2.1,
      (S4ProjectorFrames.frame_identities.2 p hp).2.2.2.2.1⟩)

def matrixAction (M : S4ProjectorFrames.M2) (z : H2) : H2 :=
  WithLp.toLp 2 (M *ᵥ WithLp.ofLp z)

/-- Actual overlap transition; the complex matrix acts on the same PiLp C² fiber. -/
theorem overlap_transitions (p : S4)
    (hn : p ∈ S4ProjectorFrames.UN) (hs : p ∈ S4ProjectorFrames.US) :
    (∀ z : H2, frameBackward (S4ProjectorFrames.FSplus p)
      (frameForward (S4ProjectorFrames.FNplus p) z) =
      matrixAction (S4ProjectorFrames.Tplus p) z) ∧
    (∀ z : H2, frameBackward (S4ProjectorFrames.FSminus p)
      (frameForward (S4ProjectorFrames.FNminus p) z) =
      matrixAction (S4ProjectorFrames.Tminus p) z) := by
  have ht := S4ProjectorFrames.transition_su2 p hn hs
  have hsframe := S4ProjectorFrames.frame_identities.2 p hs
  constructor <;> intro z
  · simp [frameBackward, frameForward, matrixAction, S4ProjectorFrames.act,
      Matrix.mulVec_mulVec, ht.1, ← Matrix.mul_assoc, hsframe.1]
  · simp [frameBackward, frameForward, matrixAction, S4ProjectorFrames.act,
      Matrix.mulVec_mulVec, ht.2.1, ← Matrix.mul_assoc, hsframe.2.2.2.1]

/-- Real-base smoothness and complex linearity are kept as separate claims. -/
theorem transition_real_smooth_complex_linear :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, S4ProjectorFrames.M2) ∞ S4ProjectorFrames.Tplus
      (S4ProjectorFrames.UN ∩ S4ProjectorFrames.US) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, S4ProjectorFrames.M2) ∞ S4ProjectorFrames.Tminus
      (S4ProjectorFrames.UN ∩ S4ProjectorFrames.US) ∧
    (∀ (M : S4ProjectorFrames.M2) (a : ℂ) (z w : H2),
      matrixAction M (z + w) = matrixAction M z + matrixAction M w ∧
      matrixAction M (a • z) = a • matrixAction M z) := by
  refine ⟨S4ProjectorFrames.frame_transition_smoothness.2.2.2.2.1,
    S4ProjectorFrames.frame_transition_smoothness.2.2.2.2.2, ?_⟩
  intro M a z w
  constructor <;> apply (WithLp.ofLp_injective 2)
  · simp [matrixAction, Matrix.mulVec_add]
  · simp [matrixAction, Matrix.mulVec_smul]

/-- The two hemispheres cover the actual sphere without a rank assumption. -/
theorem hemisphere_cover : S4ProjectorFrames.UN ∪ S4ProjectorFrames.US = Set.univ := by
  ext p
  simp only [Set.mem_union, Set.mem_univ, iff_true, S4ProjectorFrames.UN,
    S4ProjectorFrames.US, Set.mem_setOf_eq]
  by_contra h
  push_neg at h
  linarith

/-- The explicit reverse change of frame is the adjoint of the supplied SU(2) matrix. -/
theorem overlap_reverse_matrices (p : S4)
    (hn : p ∈ S4ProjectorFrames.UN) (hs : p ∈ S4ProjectorFrames.US) :
    ((S4ProjectorFrames.FNplus p)ᴴ * S4ProjectorFrames.FSplus p =
      (S4ProjectorFrames.Tplus p)ᴴ) ∧
    ((S4ProjectorFrames.FNminus p)ᴴ * S4ProjectorFrames.FSminus p =
      (S4ProjectorFrames.Tminus p)ᴴ) := by
  have ht := S4ProjectorFrames.transition_su2 p hn hs
  have hf := S4ProjectorFrames.frame_identities.2 p hs
  constructor
  · rw [ht.1, Matrix.conjTranspose_mul, Matrix.mul_assoc, hf.1, Matrix.mul_one]
  · rw [ht.2.1, Matrix.conjTranspose_mul, Matrix.mul_assoc, hf.2.2.2.1, Matrix.mul_one]

private theorem act_add (P : Mat4) (x y : H4) : act P (x + y) = act P x + act P y := by
  apply (WithLp.ofLp_injective 2)
  simp [act, S4ProjectorFrames.pact, Matrix.mulVec_add]

private theorem act_smul (P : Mat4) (a : ℂ) (x : H4) : act P (a • x) = a • act P x := by
  apply (WithLp.ofLp_injective 2)
  simp [act, S4ProjectorFrames.pact, Matrix.mulVec_smul]

/-- Actual complex vector subspace, with the same carrier as the fixed-point subtype. -/
def projectorFiber (P : Mat4) : Submodule ℂ H4 where
  carrier := {z | act P z = z}
  zero_mem' := by simp [act, S4ProjectorFrames.pact]
  add_mem' := by
    intro x y hx hy
    change act P (x + y) = x + y
    rw [act_add, hx, hy]
  smul_mem' := by
    intro a x hx
    change act P (a • x) = a • x
    rw [act_smul, hx]

/-- On either hemisphere the explicit frame is a complex-linear equivalence onto
    the literal fixed-point subspace. -/
def frameFiberEquiv (F : Mat42) (P : Mat4)
    (hleft : Fᴴ * F = 1) (hright : F * Fᴴ = P) : H2 ≃ₗ[ℂ] projectorFiber P where
  toFun z := ⟨frameForward F z, (frame_inverse F P hleft hright).2.2 z⟩
  invFun y := frameBackward F y.1
  left_inv := (frame_inverse F P hleft hright).1
  right_inv := by
    intro y
    apply Subtype.ext
    exact (frame_inverse F P hleft hright).2.1 y.1 y.2
  map_add' := by
    intro z w
    apply Subtype.ext
    apply (WithLp.ofLp_injective 2)
    simp [frameForward, S4ProjectorFrames.act, Matrix.mulVec_add]
  map_smul' := by
    intro a z
    apply Subtype.ext
    apply (WithLp.ofLp_injective 2)
    simp [frameForward, S4ProjectorFrames.act, Matrix.mulVec_smul]

/-- North/south frames supply a complex rank-two linear model at every point. -/
def plusFiberEquiv (p : S4) : H2 ≃ₗ[ℂ] projectorFiber (S4AmbientClifford.Pplus p) := by
  classical
  exact if hp : p ∈ S4ProjectorFrames.UN then
    frameFiberEquiv (S4ProjectorFrames.FNplus p) _
      (S4ProjectorFrames.frame_identities.1 p hp).1
      (S4ProjectorFrames.frame_identities.1 p hp).2.1
  else
    frameFiberEquiv (S4ProjectorFrames.FSplus p) _
      (S4ProjectorFrames.frame_identities.2 p (by
        have hc := hemisphere_cover
        have hm : p ∈ S4ProjectorFrames.UN ∪ S4ProjectorFrames.US := by rw [hc]; trivial
        exact hm.resolve_left hp)).1
      (S4ProjectorFrames.frame_identities.2 p (by
        have hc := hemisphere_cover
        have hm : p ∈ S4ProjectorFrames.UN ∪ S4ProjectorFrames.US := by rw [hc]; trivial
        exact hm.resolve_left hp)).2.1

def minusFiberEquiv (p : S4) : H2 ≃ₗ[ℂ] projectorFiber (S4AmbientClifford.Pminus p) := by
  classical
  exact if hp : p ∈ S4ProjectorFrames.UN then
    frameFiberEquiv (S4ProjectorFrames.FNminus p) _
      (S4ProjectorFrames.frame_identities.1 p hp).2.2.2.1
      (S4ProjectorFrames.frame_identities.1 p hp).2.2.2.2.1
  else
    frameFiberEquiv (S4ProjectorFrames.FSminus p) _
      (S4ProjectorFrames.frame_identities.2 p (by
        have hc := hemisphere_cover
        have hm : p ∈ S4ProjectorFrames.UN ∪ S4ProjectorFrames.US := by rw [hc]; trivial
        exact hm.resolve_left hp)).2.2.2.1
      (S4ProjectorFrames.frame_identities.2 p (by
        have hc := hemisphere_cover
        have hm : p ∈ S4ProjectorFrames.UN ∪ S4ProjectorFrames.US := by rw [hc]; trivial
        exact hm.resolve_left hp)).2.2.2.2.1

private theorem adjoint_smooth {T : S4 → S4ProjectorFrames.M2} {U : Set S4}
    (hT : ContMDiffOn (𝓡 4) 𝓘(ℝ, S4ProjectorFrames.M2) ∞ T U) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, S4ProjectorFrames.M2) ∞ (fun p => (T p)ᴴ) U := by
  apply contMDiffOn_pi_space.mpr
  intro i
  apply contMDiffOn_pi_space.mpr
  intro j
  have hij := (contMDiffOn_pi_space.mp (contMDiffOn_pi_space.mp hT j)) i
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => Complex.conjCLE z) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.contMDiff
  simpa [Matrix.conjTranspose_apply, Complex.conjCLE_apply, Function.comp_def] using hc.comp_contMDiffOn hij

theorem reverse_transitions_real_smooth :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, S4ProjectorFrames.M2) ∞
      (fun p => (S4ProjectorFrames.Tplus p)ᴴ)
      (S4ProjectorFrames.UN ∩ S4ProjectorFrames.US) ∧
    ContMDiffOn (𝓡 4) 𝓘(ℝ, S4ProjectorFrames.M2) ∞
      (fun p => (S4ProjectorFrames.Tminus p)ᴴ)
      (S4ProjectorFrames.UN ∩ S4ProjectorFrames.US) := by
  exact ⟨adjoint_smooth S4ProjectorFrames.frame_transition_smoothness.2.2.2.2.1,
    adjoint_smooth S4ProjectorFrames.frame_transition_smoothness.2.2.2.2.2⟩

/-- Same actual local charts and transition values, with real smoothness and
    complex linearity separated to avoid a false complex base-field instance. -/
theorem actual_overlap_chart_values (p : S4)
    (hn : p ∈ S4ProjectorFrames.UN) (hs : p ∈ S4ProjectorFrames.US) (z : H2) :
    (plusSouth (plusNorth.toOpenPartialHomeomorph.symm (p, z))).2 =
      matrixAction (S4ProjectorFrames.Tplus p) z ∧
    (minusSouth (minusNorth.toOpenPartialHomeomorph.symm (p, z))).2 =
      matrixAction (S4ProjectorFrames.Tminus p) z := by
  have h := overlap_transitions p hn hs
  constructor
  · simpa [plusNorth, plusSouth, projectorTrivialization, chartForward,
      chartBackward, hn] using h.1 z
  · simpa [minusNorth, minusSouth, projectorTrivialization, chartForward,
      chartBackward, hn] using h.2 z


theorem actual_reverse_overlap_chart_values (p : S4)
    (hn : p ∈ S4ProjectorFrames.UN) (hs : p ∈ S4ProjectorFrames.US) (z : H2) :
    (plusNorth (plusSouth.toOpenPartialHomeomorph.symm (p, z))).2 =
      matrixAction ((S4ProjectorFrames.Tplus p)ᴴ) z ∧
    (minusNorth (minusSouth.toOpenPartialHomeomorph.symm (p, z))).2 =
      matrixAction ((S4ProjectorFrames.Tminus p)ᴴ) z := by
  have hm := overlap_reverse_matrices p hn hs
  constructor
  · simp [plusNorth, plusSouth, projectorTrivialization, chartForward, chartBackward, hs,
      frameForward, frameBackward, matrixAction, S4ProjectorFrames.act,
      Matrix.mulVec_mulVec, hm.1]
  · simp [minusNorth, minusSouth, projectorTrivialization, chartForward, chartBackward, hs,
      frameForward, frameBackward, matrixAction, S4ProjectorFrames.act,
      Matrix.mulVec_mulVec, hm.2]

def fiberEmbed (P : S4 → Mat4) (p : S4) (z : projectorFiber (P p)) : ProjectorTotal P :=
  ⟨(p, z.1), z.2⟩

private theorem frameBackward_add (F : Mat42) (x y : H4) :
    frameBackward F (x + y) = frameBackward F x + frameBackward F y := by
  apply (WithLp.ofLp_injective 2)
  simp [frameBackward, Matrix.mulVec_add]

private theorem frameBackward_smul (F : Mat42) (a : ℂ) (x : H4) :
    frameBackward F (a • x) = a • frameBackward F x := by
  apply (WithLp.ofLp_injective 2)
  simp [frameBackward, Matrix.mulVec_smul]
run_cmd do let err ← IO.getStderr; err.putStrLn "S4_SPIN_BUNDLE:CHART_VALUES:NOT_PASS"; err.flush

/-- A complex bundle atlas over a real manifold, expressed without imposing a
    complex manifold structure on the base.  The total-space topology is fixed
    by `ProjectorTotal`; the transition formula is tied to the actual charts. -/
class RealBaseComplexProjectorAtlas (P : S4 → Mat4) where
  north : Bundle.Trivialization H2 (projectorBase P)
  south : Bundle.Trivialization H2 (projectorBase P)
  north_base : north.baseSet = S4ProjectorFrames.UN
  south_base : south.baseSet = S4ProjectorFrames.US
  fiberModel : ∀ p : S4, H2 ≃ₗ[ℂ] projectorFiber (P p)
  chart_complex_linear : ∀ (p : S4) (a : ℂ) (x y : projectorFiber (P p)),
    ((north (fiberEmbed P p (x + y))).2 = (north (fiberEmbed P p x)).2 + (north (fiberEmbed P p y)).2 ∧
     (north (fiberEmbed P p (a • x))).2 = a • (north (fiberEmbed P p x)).2) ∧
    ((south (fiberEmbed P p (x + y))).2 = (south (fiberEmbed P p x)).2 + (south (fiberEmbed P p y)).2 ∧
     (south (fiberEmbed P p (a • x))).2 = a • (south (fiberEmbed P p x)).2)
  transition : S4 → S4ProjectorFrames.M2
  transition_value : ∀ (p : S4), p ∈ S4ProjectorFrames.UN →
    p ∈ S4ProjectorFrames.US → ∀ z : H2,
    (south (north.toOpenPartialHomeomorph.symm (p, z))).2 = matrixAction (transition p) z
  reverse_value : ∀ (p : S4), p ∈ S4ProjectorFrames.UN →
    p ∈ S4ProjectorFrames.US → ∀ z : H2,
    (north (south.toOpenPartialHomeomorph.symm (p, z))).2 = matrixAction ((transition p)ᴴ) z
  transition_smooth : ContMDiffOn (𝓡 4) 𝓘(ℝ, S4ProjectorFrames.M2) ∞ transition
    (S4ProjectorFrames.UN ∩ S4ProjectorFrames.US)
  reverse_smooth : ContMDiffOn (𝓡 4) 𝓘(ℝ, S4ProjectorFrames.M2) ∞
    (fun p => (transition p)ᴴ) (S4ProjectorFrames.UN ∩ S4ProjectorFrames.US)
  unitary : ∀ p ∈ S4ProjectorFrames.UN ∩ S4ProjectorFrames.US,
    (transition p)ᴴ * transition p = 1 ∧ transition p * (transition p)ᴴ = 1
  complex_linear : ∀ (p : S4) (a : ℂ) (z w : H2),
    matrixAction (transition p) (z + w) = matrixAction (transition p) z + matrixAction (transition p) w ∧
    matrixAction (transition p) (a • z) = a • matrixAction (transition p) z

def actualPlusAtlas : RealBaseComplexProjectorAtlas S4AmbientClifford.Pplus where
  north := plusNorth
  south := plusSouth
  north_base := rfl
  south_base := rfl
  fiberModel := plusFiberEquiv
  chart_complex_linear := by
    intro p a x y
    simp only [plusNorth, plusSouth, projectorTrivialization, chartForward, fiberEmbed]
    exact ⟨⟨frameBackward_add _ _ _, frameBackward_smul _ _ _⟩,
      ⟨frameBackward_add _ _ _, frameBackward_smul _ _ _⟩⟩
  transition := S4ProjectorFrames.Tplus
  transition_value := by
    intro p hn hs z
    exact (actual_overlap_chart_values p hn hs z).1
  reverse_value := by
    intro p hn hs z
    exact (actual_reverse_overlap_chart_values p hn hs z).1
  transition_smooth := transition_real_smooth_complex_linear.1
  reverse_smooth := reverse_transitions_real_smooth.1
  unitary := by
    intro p hp
    exact ⟨(S4ProjectorFrames.transition_su2 p hp.1 hp.2).2.2.1,
      (S4ProjectorFrames.transition_su2 p hp.1 hp.2).2.2.2.1⟩
  complex_linear := by
    intro p a z w
    exact transition_real_smooth_complex_linear.2.2 (S4ProjectorFrames.Tplus p) a z w

def actualMinusAtlas : RealBaseComplexProjectorAtlas S4AmbientClifford.Pminus where
  north := minusNorth
  south := minusSouth
  north_base := rfl
  south_base := rfl
  fiberModel := minusFiberEquiv
  chart_complex_linear := by
    intro p a x y
    simp only [minusNorth, minusSouth, projectorTrivialization, chartForward, fiberEmbed]
    exact ⟨⟨frameBackward_add _ _ _, frameBackward_smul _ _ _⟩,
      ⟨frameBackward_add _ _ _, frameBackward_smul _ _ _⟩⟩
  transition := S4ProjectorFrames.Tminus
  transition_value := by
    intro p hn hs z
    exact (actual_overlap_chart_values p hn hs z).2
  reverse_value := by
    intro p hn hs z
    exact (actual_reverse_overlap_chart_values p hn hs z).2
  transition_smooth := transition_real_smooth_complex_linear.2.1
  reverse_smooth := reverse_transitions_real_smooth.2
  unitary := by
    intro p hp
    exact ⟨(S4ProjectorFrames.transition_su2 p hp.1 hp.2).2.2.2.2.2.1,
      (S4ProjectorFrames.transition_su2 p hp.1 hp.2).2.2.2.2.2.2.1⟩
  complex_linear := by
    intro p a z w
    exact transition_real_smooth_complex_linear.2.2 (S4ProjectorFrames.Tminus p) a z w

/-- The adapter exposes these exact charts and transition functions as Data. -/
theorem actual_atlas_data_values :
    actualPlusAtlas.north = plusNorth ∧ actualPlusAtlas.south = plusSouth ∧
    actualPlusAtlas.transition = S4ProjectorFrames.Tplus ∧
    actualMinusAtlas.north = minusNorth ∧ actualMinusAtlas.south = minusSouth ∧
    actualMinusAtlas.transition = S4ProjectorFrames.Tminus := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

section NativeBundle

variable (P : S4 → Mat4)

/-- The fiber is precisely the complex fixed-point submodule with its inherited H4 norm. -/
abbrev NativeFiber (p : S4) : Type := projectorFiber (P p)

def totalSpaceEquiv : Bundle.TotalSpace H2 (NativeFiber P) ≃ ProjectorTotal P where
  toFun q := ⟨(q.proj, q.snd.1), q.snd.2⟩
  invFun q := ⟨q.1.1, ⟨q.1.2, q.2⟩⟩
  left_inv q := by cases q with | mk p z => cases z; rfl
  right_inv q := by cases q with | mk q h => cases q; rfl

/-- The topology is induced from the literal subspace of S4 × H4. -/
instance nativeTotalTopology : TopologicalSpace (Bundle.TotalSpace H2 (NativeFiber P)) :=
  TopologicalSpace.induced (totalSpaceEquiv P) inferInstance

def totalSpaceHomeomorph : Bundle.TotalSpace H2 (NativeFiber P) ≃ₜ ProjectorTotal P :=
  (totalSpaceEquiv P).toHomeomorphOfIsInducing ⟨rfl⟩

theorem totalSpace_topology_value :
    (inferInstance : TopologicalSpace (Bundle.TotalSpace H2 (NativeFiber P))) =
      TopologicalSpace.induced (fun q => ((q.proj, q.snd.1) : S4 × H4)) inferInstance := by
  change TopologicalSpace.induced (totalSpaceEquiv P)
    (TopologicalSpace.induced Subtype.val (inferInstance : TopologicalSpace (S4 × H4))) = _
  rw [induced_compose]
  rfl

theorem totalSpaceEquiv_values :
    (∀ q : Bundle.TotalSpace H2 (NativeFiber P),
      (totalSpaceEquiv P q).1 = (q.proj, q.snd.1)) ∧
    (∀ q : ProjectorTotal P,
      ((totalSpaceEquiv P).symm q).proj = q.1.1 ∧
      ((totalSpaceEquiv P).symm q).snd.1 = q.1.2) := by
  exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

variable (A : RealBaseComplexProjectorAtlas P)

def nativeNorth : Bundle.Trivialization H2 (Bundle.TotalSpace.proj :
    Bundle.TotalSpace H2 (NativeFiber P) → S4) :=
  A.north.compHomeomorph (totalSpaceHomeomorph P)

def nativeSouth : Bundle.Trivialization H2 (Bundle.TotalSpace.proj :
    Bundle.TotalSpace H2 (NativeFiber P) → S4) :=
  A.south.compHomeomorph (totalSpaceHomeomorph P)

private theorem nativeNorth_linear : (nativeNorth P A).IsLinear ℂ where
  linear p hp := by
    constructor
    · intro x y
      change (A.north (fiberEmbed P p (x + y))).2 =
        (A.north (fiberEmbed P p x)).2 + (A.north (fiberEmbed P p y)).2
      exact (A.chart_complex_linear p 1 x y).1.1
    · intro a x
      change (A.north (fiberEmbed P p (a • x))).2 = a • (A.north (fiberEmbed P p x)).2
      exact (A.chart_complex_linear p a x x).1.2

private theorem nativeSouth_linear : (nativeSouth P A).IsLinear ℂ where
  linear p hp := by
    constructor
    · intro x y
      change (A.south (fiberEmbed P p (x + y))).2 =
        (A.south (fiberEmbed P p x)).2 + (A.south (fiberEmbed P p y)).2
      exact (A.chart_complex_linear p 1 x y).2.1
    · intro a x
      change (A.south (fiberEmbed P p (a • x))).2 = a • (A.south (fiberEmbed P p x)).2
      exact (A.chart_complex_linear p a x x).2.2

private theorem nativeNorth_linear_real : (nativeNorth P A).IsLinear ℝ where
  linear p hp := by
    constructor
    · intro x y
      change (A.north (fiberEmbed P p (x + y))).2 =
        (A.north (fiberEmbed P p x)).2 + (A.north (fiberEmbed P p y)).2
      exact (A.chart_complex_linear p 1 x y).1.1
    · intro a x
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) a x,
        RCLike.real_smul_eq_coe_smul (K := ℂ) a ((nativeNorth P A) ⟨p, x⟩).2]
      change (A.north (fiberEmbed P p ((a : ℂ) • x))).2 =
        (a : ℂ) • (A.north (fiberEmbed P p x)).2
      exact (A.chart_complex_linear p (a : ℂ) x x).1.2
private theorem nativeSouth_linear_real : (nativeSouth P A).IsLinear ℝ where
  linear p hp := by
    constructor
    · intro x y
      change (A.south (fiberEmbed P p (x + y))).2 =
        (A.south (fiberEmbed P p x)).2 + (A.south (fiberEmbed P p y)).2
      exact (A.chart_complex_linear p 1 x y).2.1
    · intro a x
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) a x,
        RCLike.real_smul_eq_coe_smul (K := ℂ) a ((nativeSouth P A) ⟨p, x⟩).2]
      change (A.south (fiberEmbed P p ((a : ℂ) • x))).2 =
        (a : ℂ) • (A.south (fiberEmbed P p x)).2
      exact (A.chart_complex_linear p (a : ℂ) x x).2.2
/-- The actual two-chart atlas, with the fiber topology inherited from H4. -/
@[instance_reducible] def nativeFiberBundle : FiberBundle H2 (NativeFiber P) where
  totalSpaceMk_isInducing' p := by
    have h : IsInducing (fun z : NativeFiber P p => (p, (z : H4))) :=
      isInducing_const_prod.mpr Topology.IsInducing.subtypeVal
    have hi : IsInducing (fun z : NativeFiber P p =>
        (⟨(p, (z : H4)), z.2⟩ : ProjectorTotal P)) :=
      Topology.IsInducing.subtypeVal.of_comp_iff.mp h
    convert (totalSpaceHomeomorph P).symm.isInducing.comp hi using 1
    funext z
    rfl
  trivializationAtlas' := {nativeNorth P A, nativeSouth P A}
  trivializationAt' := by
    classical
    exact fun p => if p ∈ S4ProjectorFrames.UN then nativeNorth P A else nativeSouth P A
  mem_baseSet_trivializationAt' p := by
    classical
    split_ifs with hp
    · simpa [nativeNorth, Bundle.Trivialization.compHomeomorph, A.north_base] using hp
    · have hc : p ∈ S4ProjectorFrames.UN ∪ S4ProjectorFrames.US := by
        rw [hemisphere_cover]; trivial
      have hs := hc.resolve_left hp
      simpa [nativeSouth, Bundle.Trivialization.compHomeomorph, A.south_base] using hs
  trivialization_mem_atlas' p := by
    classical
    split_ifs <;> simp

end NativeBundle

instance plusAtlasInstance : RealBaseComplexProjectorAtlas S4AmbientClifford.Pplus := actualPlusAtlas
instance minusAtlasInstance : RealBaseComplexProjectorAtlas S4AmbientClifford.Pminus := actualMinusAtlas

/-- Matrix action as a continuous complex-linear map on the original Euclidean norm. -/
def matrixActionComplex : S4ProjectorFrames.M2 →L[ℂ] (H2 →L[ℂ] H2) :=
  ((LinearMap.toContinuousLinearMap : (H2 →ₗ[ℂ] H2) ≃ₗ[ℂ] H2 →L[ℂ] H2).toLinearMap.comp
    (Matrix.toEuclideanLin : S4ProjectorFrames.M2 ≃ₗ[ℂ] H2 →ₗ[ℂ] H2).toLinearMap).toContinuousLinearMap

def matrixActionReal : S4ProjectorFrames.M2 →L[ℝ] (H2 →L[ℝ] H2) :=
  (ContinuousLinearMap.restrictScalarsIsometry ℂ H2 H2 ℝ ℝ).toContinuousLinearMap.comp
    (matrixActionComplex.restrictScalars ℝ)

theorem matrixActionCLM_values (M : S4ProjectorFrames.M2) (z : H2) :
    matrixActionComplex M z = matrixAction M z ∧ matrixActionReal M z = matrixAction M z := by
  constructor <;> rfl

section NativeInstances
variable (P : S4 → Mat4) [A : RealBaseComplexProjectorAtlas P]
local instance : FiberBundle H2 (NativeFiber P) := nativeFiberBundle P A
local instance : (nativeNorth P A).IsLinear ℂ := nativeNorth_linear P A
local instance : (nativeSouth P A).IsLinear ℂ := nativeSouth_linear P A
local instance : (nativeNorth P A).IsLinear ℝ := nativeNorth_linear_real P A
local instance : (nativeSouth P A).IsLinear ℝ := nativeSouth_linear_real P A

private theorem nativeAtlas_member (e : Bundle.Trivialization H2
    (Bundle.TotalSpace.proj : Bundle.TotalSpace H2 (NativeFiber P) → S4))
    [h : MemTrivializationAtlas e] : e = nativeNorth P A ∨ e = nativeSouth P A := by
  have hmem := h.out
  change e ∈ ({nativeNorth P A, nativeSouth P A} : Set _) at hmem
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem

private theorem coord_same (𝕜 : Type) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 H2] [∀ p, Module 𝕜 (NativeFiber P p)]
    (e : Bundle.Trivialization H2 (Bundle.TotalSpace.proj : Bundle.TotalSpace H2 (NativeFiber P) → S4))
    [e.IsLinear 𝕜] (p : S4) (hp : p ∈ e.baseSet) :
    (e.coordChangeL 𝕜 e p : H2 →L[𝕜] H2) = ContinuousLinearMap.id 𝕜 H2 := by
  apply ContinuousLinearMap.ext
  intro z
  change e.coordChangeL 𝕜 e p z = z
  rw [Bundle.Trivialization.coordChangeL_apply e e ⟨hp, hp⟩]
  exact congrArg Prod.snd (e.apply_mk_symm hp z)

private theorem coord_north_south_complex (p : S4)
    (hp : p ∈ S4ProjectorFrames.UN ∩ S4ProjectorFrames.US) :
    ((nativeNorth P A).coordChangeL ℂ (nativeSouth P A) p : H2 →L[ℂ] H2) =
      matrixActionComplex (A.transition p) := by
  apply ContinuousLinearMap.ext
  intro z
  change (nativeNorth P A).coordChangeL ℂ (nativeSouth P A) p z = matrixActionComplex (A.transition p) z
  have hb : p ∈ (nativeNorth P A).baseSet ∩ (nativeSouth P A).baseSet := by
    change p ∈ A.north.baseSet ∩ A.south.baseSet
    rw [A.north_base, A.south_base]
    exact hp
  rw [Bundle.Trivialization.coordChangeL_apply' _ _ hb z]
  change (A.south ((totalSpaceHomeomorph P)
    ((totalSpaceHomeomorph P).symm (A.north.toOpenPartialHomeomorph.symm (p, z))))).2 =
      matrixAction (A.transition p) z
  rw [(totalSpaceHomeomorph P).apply_symm_apply]
  exact A.transition_value p hp.1 hp.2 z
private theorem coord_south_north_complex (p : S4)
    (hp : p ∈ S4ProjectorFrames.US ∩ S4ProjectorFrames.UN) :
    ((nativeSouth P A).coordChangeL ℂ (nativeNorth P A) p : H2 →L[ℂ] H2) =
      matrixActionComplex ((A.transition p)ᴴ) := by
  apply ContinuousLinearMap.ext
  intro z
  change (nativeSouth P A).coordChangeL ℂ (nativeNorth P A) p z = matrixActionComplex ((A.transition p)ᴴ) z
  have hb : p ∈ (nativeSouth P A).baseSet ∩ (nativeNorth P A).baseSet := by
    change p ∈ A.south.baseSet ∩ A.north.baseSet
    rw [A.south_base, A.north_base]
    exact hp
  rw [Bundle.Trivialization.coordChangeL_apply' _ _ hb z]
  change (A.north ((totalSpaceHomeomorph P)
    ((totalSpaceHomeomorph P).symm (A.south.toOpenPartialHomeomorph.symm (p, z))))).2 =
      matrixAction ((A.transition p)ᴴ) z
  rw [(totalSpaceHomeomorph P).apply_symm_apply]
  exact A.reverse_value p hp.2 hp.1 z
private theorem coord_north_south_real (p : S4)
    (hp : p ∈ S4ProjectorFrames.UN ∩ S4ProjectorFrames.US) :
    ((nativeNorth P A).coordChangeL ℝ (nativeSouth P A) p : H2 →L[ℝ] H2) =
      matrixActionReal (A.transition p) := by
  apply ContinuousLinearMap.ext
  intro z
  change (nativeNorth P A).coordChangeL ℝ (nativeSouth P A) p z = matrixActionReal (A.transition p) z
  have hb : p ∈ (nativeNorth P A).baseSet ∩ (nativeSouth P A).baseSet := by
    change p ∈ A.north.baseSet ∩ A.south.baseSet
    rw [A.north_base, A.south_base]
    exact hp
  rw [Bundle.Trivialization.coordChangeL_apply' _ _ hb z]
  change (A.south ((totalSpaceHomeomorph P)
    ((totalSpaceHomeomorph P).symm (A.north.toOpenPartialHomeomorph.symm (p, z))))).2 =
      matrixAction (A.transition p) z
  rw [(totalSpaceHomeomorph P).apply_symm_apply]
  exact A.transition_value p hp.1 hp.2 z
private theorem coord_south_north_real (p : S4)
    (hp : p ∈ S4ProjectorFrames.US ∩ S4ProjectorFrames.UN) :
    ((nativeSouth P A).coordChangeL ℝ (nativeNorth P A) p : H2 →L[ℝ] H2) =
      matrixActionReal ((A.transition p)ᴴ) := by
  apply ContinuousLinearMap.ext
  intro z
  change (nativeSouth P A).coordChangeL ℝ (nativeNorth P A) p z = matrixActionReal ((A.transition p)ᴴ) z
  have hb : p ∈ (nativeSouth P A).baseSet ∩ (nativeNorth P A).baseSet := by
    change p ∈ A.south.baseSet ∩ A.north.baseSet
    rw [A.south_base, A.north_base]
    exact hp
  rw [Bundle.Trivialization.coordChangeL_apply' _ _ hb z]
  change (A.north ((totalSpaceHomeomorph P)
    ((totalSpaceHomeomorph P).symm (A.south.toOpenPartialHomeomorph.symm (p, z))))).2 =
      matrixAction ((A.transition p)ᴴ) z
  rw [(totalSpaceHomeomorph P).apply_symm_apply]
  exact A.reverse_value p hp.2 hp.1 z
/-- Complex vector-bundle structure on the literal projector submodule fibers. -/
def nativeVectorBundleComplex : VectorBundle ℂ H2 (NativeFiber P) where
  trivialization_linear' e _ := by
    rcases nativeAtlas_member P e with he | he
    · subst e; exact nativeNorth_linear P A
    · subst e; exact nativeSouth_linear P A
  continuousOn_coordChange' e e' _ _ := by
    rcases nativeAtlas_member P e with he | he <;>
      rcases nativeAtlas_member P e' with he' | he' <;> subst e <;> subst e'
    · refine (continuousOn_const : ContinuousOn (fun _ : S4 => ContinuousLinearMap.id ℂ H2) _).congr ?_
      intro p hp
      exact coord_same P ℂ _ p hp.1
    · change ContinuousOn _ (A.north.baseSet ∩ A.south.baseSet)
      rw [A.north_base, A.south_base]
      have h : ContinuousOn (fun p : S4 => matrixActionComplex (A.transition p))
          (S4ProjectorFrames.UN ∩ S4ProjectorFrames.US) := by
        simpa only [Function.comp_def] using matrixActionComplex.continuous.comp_continuousOn A.transition_smooth.continuousOn
      exact h.congr (fun p hp => coord_north_south_complex P p hp)
    · change ContinuousOn _ (A.south.baseSet ∩ A.north.baseSet)
      rw [A.south_base, A.north_base]
      have h : ContinuousOn (fun p : S4 => matrixActionComplex ((A.transition p)ᴴ))
          (S4ProjectorFrames.US ∩ S4ProjectorFrames.UN) := by
        simpa only [Function.comp_def, Set.inter_comm] using matrixActionComplex.continuous.comp_continuousOn A.reverse_smooth.continuousOn
      exact h.congr (fun p hp => coord_south_north_complex P p hp)
    · refine (continuousOn_const : ContinuousOn (fun _ : S4 => ContinuousLinearMap.id ℂ H2) _).congr ?_
      intro p hp
      exact coord_same P ℂ _ p hp.1
/-- Restrict exactly the same fiber and coordinate maps to real scalars. -/
def nativeVectorBundleReal : VectorBundle ℝ H2 (NativeFiber P) where
  trivialization_linear' e _ := by
    rcases nativeAtlas_member P e with he | he
    · subst e; exact nativeNorth_linear_real P A
    · subst e; exact nativeSouth_linear_real P A
  continuousOn_coordChange' e e' _ _ := by
    rcases nativeAtlas_member P e with he | he <;>
      rcases nativeAtlas_member P e' with he' | he' <;> subst e <;> subst e'
    · refine (continuousOn_const : ContinuousOn (fun _ : S4 => ContinuousLinearMap.id ℝ H2) _).congr ?_
      intro p hp
      exact coord_same P ℝ _ p hp.1
    · change ContinuousOn _ (A.north.baseSet ∩ A.south.baseSet)
      rw [A.north_base, A.south_base]
      have h : ContinuousOn (fun p : S4 => matrixActionReal (A.transition p))
          (S4ProjectorFrames.UN ∩ S4ProjectorFrames.US) := by
        simpa only [Function.comp_def] using matrixActionReal.continuous.comp_continuousOn A.transition_smooth.continuousOn
      exact h.congr (fun p hp => coord_north_south_real P p hp)
    · change ContinuousOn _ (A.south.baseSet ∩ A.north.baseSet)
      rw [A.south_base, A.north_base]
      have h : ContinuousOn (fun p : S4 => matrixActionReal ((A.transition p)ᴴ))
          (S4ProjectorFrames.US ∩ S4ProjectorFrames.UN) := by
        simpa only [Function.comp_def, Set.inter_comm] using matrixActionReal.continuous.comp_continuousOn A.reverse_smooth.continuousOn
      exact h.congr (fun p hp => coord_south_north_real P p hp)
    · refine (continuousOn_const : ContinuousOn (fun _ : S4 => ContinuousLinearMap.id ℝ H2) _).congr ?_
      intro p hp
      exact coord_same P ℝ _ p hp.1
local instance : VectorBundle ℝ H2 (NativeFiber P) := nativeVectorBundleReal P

def nativeSmoothVectorBundle : ContMDiffVectorBundle ∞ H2 (NativeFiber P) (𝓡 4) where
  contMDiffOn_coordChangeL e e' _ _ := by
    rcases nativeAtlas_member P e with he | he <;>
      rcases nativeAtlas_member P e' with he' | he' <;> subst e <;> subst e'
    · refine (contMDiffOn_const : ContMDiffOn (𝓡 4) 𝓘(ℝ, H2 →L[ℝ] H2) ∞
        (fun _ : S4 => ContinuousLinearMap.id ℝ H2) _).congr ?_
      intro p hp
      exact coord_same P ℝ _ p hp.1
    · change ContMDiffOn (𝓡 4) 𝓘(ℝ, H2 →L[ℝ] H2) ∞ _ (A.north.baseSet ∩ A.south.baseSet)
      rw [A.north_base, A.south_base]
      have h : ContMDiffOn (𝓡 4) 𝓘(ℝ, H2 →L[ℝ] H2) ∞
          (fun p : S4 => matrixActionReal (A.transition p))
          (S4ProjectorFrames.UN ∩ S4ProjectorFrames.US) := by
        simpa only [Function.comp_def] using matrixActionReal.contDiff.contMDiff.comp_contMDiffOn A.transition_smooth
      exact h.congr (fun p hp => coord_north_south_real P p hp)
    · change ContMDiffOn (𝓡 4) 𝓘(ℝ, H2 →L[ℝ] H2) ∞ _ (A.south.baseSet ∩ A.north.baseSet)
      rw [A.south_base, A.north_base]
      have h : ContMDiffOn (𝓡 4) 𝓘(ℝ, H2 →L[ℝ] H2) ∞
          (fun p : S4 => matrixActionReal ((A.transition p)ᴴ))
          (S4ProjectorFrames.US ∩ S4ProjectorFrames.UN) := by
        simpa only [Function.comp_def, Set.inter_comm] using matrixActionReal.contDiff.contMDiff.comp_contMDiffOn A.reverse_smooth
      exact h.congr (fun p hp => coord_south_north_real P p hp)
    · refine (contMDiffOn_const : ContMDiffOn (𝓡 4) 𝓘(ℝ, H2 →L[ℝ] H2) ∞
        (fun _ : S4 => ContinuousLinearMap.id ℝ H2) _).congr ?_
      intro p hp
      exact coord_same P ℝ _ p hp.1
end NativeInstances

abbrev NativePlus := NativeFiber S4AmbientClifford.Pplus
abbrev NativeMinus := NativeFiber S4AmbientClifford.Pminus

instance plusFiberBundle : FiberBundle H2 NativePlus :=
  nativeFiberBundle S4AmbientClifford.Pplus actualPlusAtlas
instance minusFiberBundle : FiberBundle H2 NativeMinus :=
  nativeFiberBundle S4AmbientClifford.Pminus actualMinusAtlas

instance plusVectorBundleComplex : VectorBundle ℂ H2 NativePlus :=
  nativeVectorBundleComplex S4AmbientClifford.Pplus
instance minusVectorBundleComplex : VectorBundle ℂ H2 NativeMinus :=
  nativeVectorBundleComplex S4AmbientClifford.Pminus
instance plusVectorBundleReal : VectorBundle ℝ H2 NativePlus :=
  nativeVectorBundleReal S4AmbientClifford.Pplus
instance minusVectorBundleReal : VectorBundle ℝ H2 NativeMinus :=
  nativeVectorBundleReal S4AmbientClifford.Pminus
instance plusSmoothVectorBundle : ContMDiffVectorBundle ∞ H2 NativePlus (𝓡 4) :=
  nativeSmoothVectorBundle S4AmbientClifford.Pplus
instance minusSmoothVectorBundle : ContMDiffVectorBundle ∞ H2 NativeMinus (𝓡 4) :=
  nativeSmoothVectorBundle S4AmbientClifford.Pminus

/-- Actual chiral Clifford action, now with the same bundled submodule fibers. -/
def nativeCliffordPlus (p : S4) (v : Tangent p) : NativePlus p →ₗ[ℂ] NativeMinus p where
  toFun z := ⟨(cliffordPlus p v ⟨z.1, z.2⟩).1, (cliffordPlus p v ⟨z.1, z.2⟩).2⟩
  map_add' x y := by
    apply Subtype.ext
    exact act_add (S4NativeClifford.nativeClifford p v) x.1 y.1
  map_smul' a x := by
    apply Subtype.ext
    exact act_smul (S4NativeClifford.nativeClifford p v) a x.1

def nativeCliffordMinus (p : S4) (v : Tangent p) : NativeMinus p →ₗ[ℂ] NativePlus p where
  toFun z := ⟨(cliffordMinus p v ⟨z.1, z.2⟩).1, (cliffordMinus p v ⟨z.1, z.2⟩).2⟩
  map_add' x y := by
    apply Subtype.ext
    exact act_add (S4NativeClifford.nativeClifford p v) x.1 y.1
  map_smul' a x := by
    apply Subtype.ext
    exact act_smul (S4NativeClifford.nativeClifford p v) a x.1

theorem nativeClifford_action_values (p : S4) (v : Tangent p) :
    (∀ z : NativePlus p, (nativeCliffordPlus p v z).1 =
      act (S4NativeClifford.nativeClifford p v) z.1) ∧
    (∀ z : NativeMinus p, (nativeCliffordMinus p v z).1 =
      act (S4NativeClifford.nativeClifford p v) z.1) := by
  exact ⟨fun _ => rfl, fun _ => rfl⟩

private theorem act_matrix_add (A B : Mat4) (z : H4) :
    act (A + B) z = act A z + act B z := by
  apply (WithLp.ofLp_injective 2)
  simp [act, S4ProjectorFrames.pact, Matrix.add_mulVec]

private theorem act_matrix_smul (a : ℂ) (A : Mat4) (z : H4) :
    act (a • A) z = a • act A z := by
  apply (WithLp.ofLp_injective 2)
  simp [act, S4ProjectorFrames.pact, Matrix.smul_mulVec]

private theorem act_matrix_one (z : H4) : act (1 : Mat4) z = z := by
  apply (WithLp.ofLp_injective 2)
  simp [act, S4ProjectorFrames.pact]

/-- The native chiral maps satisfy the actual Clifford relation on both
    fixed-point fibers, with the original round metric and sign. -/
theorem nativeClifford_chiral_relations (p : S4) (v w : Tangent p) :
    (∀ z : NativePlus p,
      nativeCliffordMinus p v (nativeCliffordPlus p w z) +
        nativeCliffordMinus p w (nativeCliffordPlus p v z) =
        ((-2 : ℂ) * (S4StereographicMetric.roundInner p v w : ℂ)) • z) ∧
    (∀ z : NativeMinus p,
      nativeCliffordPlus p v (nativeCliffordMinus p w z) +
        nativeCliffordPlus p w (nativeCliffordMinus p v z) =
        ((-2 : ℂ) * (S4StereographicMetric.roundInner p v w : ℂ)) • z) := by
  have h := (S4NativeClifford.native_clifford_contract.2.1 p v w).1
  constructor <;> intro z <;> apply Subtype.ext
  all_goals
    change act (S4NativeClifford.nativeClifford p v)
        (act (S4NativeClifford.nativeClifford p w) z.1) +
      act (S4NativeClifford.nativeClifford p w)
        (act (S4NativeClifford.nativeClifford p v) z.1) = _
    rw [← act_mul, ← act_mul, ← act_matrix_add, h, act_matrix_smul, act_matrix_one] <;> rfl

/-- Underlying inclusion into the original product, retaining the H4 norm. -/
def nativeEmbedding (P : S4 → Mat4) : Bundle.TotalSpace H2 (NativeFiber P) → S4 × H4 :=
  fun q => (q.proj, q.snd.1)

private theorem frameForward_contDiff :
    ContDiff ℝ ∞ (fun q : Mat42 × H2 => frameForward q.1 q.2) := by
  apply (contDiff_piLp 2).2
  intro i
  simp only [frameForward, S4ProjectorFrames.act, PiLp.toLp_apply,
    Matrix.mulVec, dotProduct]
  fun_prop

section EmbeddingSmooth
variable (P : S4 → Mat4) [A : RealBaseComplexProjectorAtlas P]
local instance : FiberBundle H2 (NativeFiber P) := nativeFiberBundle P A

/-- A chart with its literal frame makes the product inclusion smooth at a point. -/
private theorem nativeEmbedding_smoothAt_of_frame
    (F : S4 → Mat42) (U : Set S4) (hU : IsOpen U)
    (hF : ContMDiffOn (𝓡 4) 𝓘(ℝ, Mat42) ∞ F U)
    (hframe : ∀ p ∈ U, (F p)ᴴ * F p = 1 ∧ F p * (F p)ᴴ = P p)
    (e : Bundle.Trivialization H2 (Bundle.TotalSpace.proj :
      Bundle.TotalSpace H2 (NativeFiber P) → S4))
    (hchart : ∀ r : Bundle.TotalSpace H2 (NativeFiber P),
      (e r).2 = frameBackward (F r.proj) r.snd.1)
    (q : Bundle.TotalSpace H2 (NativeFiber P)) (hq : q.proj ∈ U)
    (he : FiberBundle.trivializationAt H2 (NativeFiber P) q.proj = e) :
    ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, H2)) ((𝓡 4).prod 𝓘(ℝ, H4)) ∞
      (nativeEmbedding P) q := by
  have hproj : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, H2)) (𝓡 4) ∞
      (fun r : Bundle.TotalSpace H2 (NativeFiber P) => r.proj) q :=
    Bundle.contMDiffAt_proj (NativeFiber P)
  have hid : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, H2)) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (id : Bundle.TotalSpace H2 (NativeFiber P) → _) q := contMDiffAt_id
  have hc := (Bundle.contMDiffAt_totalSpace.mp hid).2
  change ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, H2)) 𝓘(ℝ, H2) ∞
    (fun r : Bundle.TotalSpace H2 (NativeFiber P) =>
      (FiberBundle.trivializationAt H2 (NativeFiber P) q.proj r).2) q at hc
  rw [he] at hc
  have hfp := (hF.contMDiffAt (hU.mem_nhds hq)).comp q hproj
  have hpair : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, H2)) 𝓘(ℝ, Mat42 × H2) ∞
      (fun r : Bundle.TotalSpace H2 (NativeFiber P) => (F r.proj, (e r).2)) q := by
    simpa only [Function.comp_def] using hfp.prodMk_space hc
  have hforward := frameForward_contDiff.contMDiff.contMDiffAt.comp q hpair
  have heq : (fun r : Bundle.TotalSpace H2 (NativeFiber P) => r.snd.1) =ᶠ[𝓝 q]
      (fun r => frameForward (F r.proj) (e r).2) := by
    filter_upwards [hproj.continuousAt (hU.mem_nhds hq)] with r hr
    rw [hchart r]
    exact ((frame_inverse (F r.proj) (P r.proj) (hframe r.proj hr).1
      (hframe r.proj hr).2).2.1 r.snd.1 r.snd.2).symm
  exact hproj.prodMk (hforward.congr_of_eventuallyEq heq)

end EmbeddingSmooth

/-- The literal ± total-space inclusions are smooth on the native real base. -/
theorem nativePlus_embedding_smooth :
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, H2)) ((𝓡 4).prod 𝓘(ℝ, H4)) ∞
      (nativeEmbedding S4AmbientClifford.Pplus) := by
  classical
  intro q
  by_cases hn : q.proj ∈ S4ProjectorFrames.UN
  · refine nativeEmbedding_smoothAt_of_frame S4AmbientClifford.Pplus
      S4ProjectorFrames.FNplus S4ProjectorFrames.UN UN_open
      S4ProjectorFrames.frame_transition_smoothness.1
      (fun p hp => ⟨(S4ProjectorFrames.frame_identities.1 p hp).1,
        (S4ProjectorFrames.frame_identities.1 p hp).2.1⟩)
      (nativeNorth S4AmbientClifford.Pplus actualPlusAtlas) ?_ q hn ?_
    · intro r; rfl
    · change (if q.proj ∈ S4ProjectorFrames.UN then _ else _) = _
      simp [hn, plusAtlasInstance, minusAtlasInstance]
  · have hs : q.proj ∈ S4ProjectorFrames.US := by
      have h : q.proj ∈ S4ProjectorFrames.UN ∪ S4ProjectorFrames.US := by
        rw [hemisphere_cover]; trivial
      exact h.resolve_left hn
    refine nativeEmbedding_smoothAt_of_frame S4AmbientClifford.Pplus
      S4ProjectorFrames.FSplus S4ProjectorFrames.US US_open
      S4ProjectorFrames.frame_transition_smoothness.2.2.1
      (fun p hp => ⟨(S4ProjectorFrames.frame_identities.2 p hp).1,
        (S4ProjectorFrames.frame_identities.2 p hp).2.1⟩)
      (nativeSouth S4AmbientClifford.Pplus actualPlusAtlas) ?_ q hs ?_
    · intro r; rfl
    · change (if q.proj ∈ S4ProjectorFrames.UN then _ else _) = _
      simp [hn, plusAtlasInstance, minusAtlasInstance]

theorem nativeMinus_embedding_smooth :
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, H2)) ((𝓡 4).prod 𝓘(ℝ, H4)) ∞
      (nativeEmbedding S4AmbientClifford.Pminus) := by
  classical
  intro q
  by_cases hn : q.proj ∈ S4ProjectorFrames.UN
  · refine nativeEmbedding_smoothAt_of_frame S4AmbientClifford.Pminus
      S4ProjectorFrames.FNminus S4ProjectorFrames.UN UN_open
      S4ProjectorFrames.frame_transition_smoothness.2.1
      (fun p hp => ⟨(S4ProjectorFrames.frame_identities.1 p hp).2.2.2.1,
        (S4ProjectorFrames.frame_identities.1 p hp).2.2.2.2.1⟩)
      (nativeNorth S4AmbientClifford.Pminus actualMinusAtlas) ?_ q hn ?_
    · intro r; rfl
    · change (if q.proj ∈ S4ProjectorFrames.UN then _ else _) = _
      simp [hn, plusAtlasInstance, minusAtlasInstance]
  · have hs : q.proj ∈ S4ProjectorFrames.US := by
      have h : q.proj ∈ S4ProjectorFrames.UN ∪ S4ProjectorFrames.US := by
        rw [hemisphere_cover]; trivial
      exact h.resolve_left hn
    refine nativeEmbedding_smoothAt_of_frame S4AmbientClifford.Pminus
      S4ProjectorFrames.FSminus S4ProjectorFrames.US US_open
      S4ProjectorFrames.frame_transition_smoothness.2.2.2.1
      (fun p hp => ⟨(S4ProjectorFrames.frame_identities.2 p hp).2.2.2.1,
        (S4ProjectorFrames.frame_identities.2 p hp).2.2.2.2.1⟩)
      (nativeSouth S4AmbientClifford.Pminus actualMinusAtlas) ?_ q hs ?_
    · intro r; rfl
    · change (if q.proj ∈ S4ProjectorFrames.UN then _ else _) = _
      simp [hn, plusAtlasInstance, minusAtlasInstance]

theorem nativeEmbedding_values :
    nativeEmbedding S4AmbientClifford.Pplus =
      (fun q : Bundle.TotalSpace H2 NativePlus => (q.proj, q.snd.1)) ∧
    nativeEmbedding S4AmbientClifford.Pminus =
      (fun q : Bundle.TotalSpace H2 NativeMinus => (q.proj, q.snd.1)) := by
  exact ⟨rfl, rfl⟩

/-- Exposes the actual installed classes rather than an atlas-existence assumption. -/
theorem native_bundle_supply :
    Nonempty (FiberBundle H2 NativePlus) ∧ Nonempty (FiberBundle H2 NativeMinus) ∧
    VectorBundle ℂ H2 NativePlus ∧ VectorBundle ℂ H2 NativeMinus ∧
    VectorBundle ℝ H2 NativePlus ∧ VectorBundle ℝ H2 NativeMinus ∧
    ContMDiffVectorBundle ∞ H2 NativePlus (𝓡 4) ∧
    ContMDiffVectorBundle ∞ H2 NativeMinus (𝓡 4) := by
  exact ⟨⟨plusFiberBundle⟩, ⟨minusFiberBundle⟩, plusVectorBundleComplex,
    minusVectorBundleComplex, plusVectorBundleReal, minusVectorBundleReal,
    plusSmoothVectorBundle, minusSmoothVectorBundle⟩

theorem native_fiber_values :
    NativePlus = (fun p : S4 => ((projectorFiber (S4AmbientClifford.Pplus p) : Submodule ℂ H4) : Type)) ∧
    NativeMinus = (fun p : S4 => ((projectorFiber (S4AmbientClifford.Pminus p) : Submodule ℂ H4) : Type)) ∧
    (∀ p : S4, ∀ z : NativePlus p, ‖z‖ = ‖(z : H4)‖) ∧
    (∀ p : S4, ∀ z : NativeMinus p, ‖z‖ = ‖(z : H4)‖) := by
  exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem nativeClifford_function_values :
    (fun (p : S4) (v : Tangent p) (z : NativePlus p) => (nativeCliffordPlus p v z).1) =
      (fun (p : S4) (v : Tangent p) (z : NativePlus p) =>
        act (S4NativeClifford.nativeClifford p v) z.1) ∧
    (fun (p : S4) (v : Tangent p) (z : NativeMinus p) => (nativeCliffordMinus p v z).1) =
      (fun (p : S4) (v : Tangent p) (z : NativeMinus p) =>
        act (S4NativeClifford.nativeClifford p v) z.1) := by
  exact ⟨rfl, rfl⟩
run_cmd do let err ← IO.getStderr; err.putStrLn "S4_SPIN_BUNDLE:SOURCE_EOF:NOT_PASS"; err.flush

end KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles



















































