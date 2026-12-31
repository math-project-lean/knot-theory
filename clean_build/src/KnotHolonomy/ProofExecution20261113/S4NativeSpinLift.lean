import KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles

/-! Draft only: actual native chiral spin lifts. No connection or analytic claim. -/
noncomputable section
open Set Function Bundle Manifold Topology Filter
open scoped Manifold Matrix ComplexConjugate ContDiff Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4NativeSpinLift

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_NATIVE_SPIN_LIFT:BEGIN:NOT_PASS"; err.flush

abbrev S4 := S4NativeSpinBundles.S4
abbrev H2 := S4NativeSpinBundles.H2
abbrev H4 := S4NativeSpinBundles.H4
abbrev Mat4 := S4NativeSpinBundles.Mat4
abbrev NativePlus := S4NativeSpinBundles.NativePlus
abbrev NativeMinus := S4NativeSpinBundles.NativeMinus
abbrev Tangent := S4NativeSpinBundles.Tangent
abbrev act := S4NativeSpinBundles.act
abbrev R := RoundS4CyclicGeometry.sphereRotate
abbrev U := S4AmbientClifford.U

private theorem act_mul (A B : Mat4) (z : H4) :
    act (A * B) z = act A (act B z) := by
  simp only [act, S4ProjectorFrames.pact, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

private theorem act_one (z : H4) : act (1 : Mat4) z = z := by
  apply (WithLp.ofLp_injective 2)
  simp [act, S4ProjectorFrames.pact]

private theorem act_add (A : Mat4) (x y : H4) : act A (x + y) = act A x + act A y := by
  apply (WithLp.ofLp_injective 2)
  simp [act, S4ProjectorFrames.pact, Matrix.mulVec_add]

private theorem act_smul (A : Mat4) (a : ℂ) (x : H4) : act A (a • x) = a • act A x := by
  apply (WithLp.ofLp_injective 2)
  simp [act, S4ProjectorFrames.pact, Matrix.mulVec_smul]

private theorem projector_intertwine (θ : ℝ) (p : S4) :
    S4AmbientClifford.Pplus (R θ p) * U θ = U θ * S4AmbientClifford.Pplus p ∧
    S4AmbientClifford.Pminus (R θ p) * U θ = U θ * S4AmbientClifford.Pminus p := by
  have h := S4AmbientClifford.spin_rotation.2.2.2.2.2.2 θ p
  have hi := S4AmbientClifford.spin_rotation.2.2.1 (-θ)
  simp only [neg_neg] at hi
  constructor
  · rw [← h.1]
    simp [Matrix.mul_assoc, hi]
  · rw [← h.2]
    simp [Matrix.mul_assoc, hi]

def liftPlus (θ : ℝ) (p : S4) : NativePlus p →ₗ[ℂ] NativePlus (R θ p) where
  toFun z := ⟨act (U θ) z.1, by
    change act (S4AmbientClifford.Pplus (R θ p)) (act (U θ) z.1) = act (U θ) z.1
    have hz := z.2
    change act (S4AmbientClifford.Pplus p) (z : H4) = (z : H4) at hz
    rw [← act_mul, (projector_intertwine θ p).1, act_mul, hz]⟩
  map_add' x y := Subtype.ext (act_add _ _ _)
  map_smul' a x := Subtype.ext (act_smul _ _ _)

def liftMinus (θ : ℝ) (p : S4) : NativeMinus p →ₗ[ℂ] NativeMinus (R θ p) where
  toFun z := ⟨act (U θ) z.1, by
    change act (S4AmbientClifford.Pminus (R θ p)) (act (U θ) z.1) = act (U θ) z.1
    have hz := z.2
    change act (S4AmbientClifford.Pminus p) (z : H4) = (z : H4) at hz
    rw [← act_mul, (projector_intertwine θ p).2, act_mul, hz]⟩
  map_add' x y := Subtype.ext (act_add _ _ _)
  map_smul' a x := Subtype.ext (act_smul _ _ _)

def totalPlus (θ : ℝ) : Bundle.TotalSpace H2 NativePlus → Bundle.TotalSpace H2 NativePlus :=
  fun q => ⟨R θ q.proj, liftPlus θ q.proj q.snd⟩

def totalMinus (θ : ℝ) : Bundle.TotalSpace H2 NativeMinus → Bundle.TotalSpace H2 NativeMinus :=
  fun q => ⟨R θ q.proj, liftMinus θ q.proj q.snd⟩

theorem lift_function_values :
    (fun (θ : ℝ) (p : S4) (z : NativePlus p) => (liftPlus θ p z : H4)) =
      (fun (θ : ℝ) (p : S4) (z : NativePlus p) => act (U θ) (z : H4)) ∧
    (fun (θ : ℝ) (p : S4) (z : NativeMinus p) => (liftMinus θ p z : H4)) =
      (fun (θ : ℝ) (p : S4) (z : NativeMinus p) => act (U θ) (z : H4)) := by
  exact ⟨rfl, rfl⟩

theorem total_function_values :
    totalPlus = (fun θ q => ⟨R θ q.proj, liftPlus θ q.proj q.snd⟩) ∧
    totalMinus = (fun θ q => ⟨R θ q.proj, liftMinus θ q.proj q.snd⟩) := by
  exact ⟨rfl, rfl⟩

private theorem act_unitary_norm (θ : ℝ) (z : H4) : ‖act (U θ) z‖ = ‖z‖ := by
  have hu : (U θ)ᴴ * U θ = 1 := by
    rw [S4AmbientClifford.spin_rotation.1 θ]
    simpa using S4AmbientClifford.spin_rotation.2.2.1 (-θ)
  have hi : inner ℂ (act (U θ) z) (act (U θ) z) = inner ℂ z z := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [act, S4ProjectorFrames.pact, WithLp.ofLp_toLp]
    rw [dotProduct_comm, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, hu,
      Matrix.one_mulVec, dotProduct_comm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, @InnerProductSpace.norm_sq_eq_re_inner ℂ]
  exact congrArg Complex.re hi

theorem fiber_norm (θ : ℝ) (p : S4) :
    (∀ z : NativePlus p, ‖liftPlus θ p z‖ = ‖z‖) ∧
    (∀ z : NativeMinus p, ‖liftMinus θ p z‖ = ‖z‖) := by
  exact ⟨fun z => act_unitary_norm θ z.1, fun z => act_unitary_norm θ z.1⟩

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_NATIVE_SPIN_LIFT:FIBER_DRAFT:NOT_PASS"; err.flush

private theorem U_zero : U 0 = 1 := by
  simp [U, S4AmbientClifford.U]

private theorem act_neg (A : Mat4) (z : H4) : act (-A) z = -act A z := by
  apply (WithLp.ofLp_injective 2)
  ext i
  simp [act, S4ProjectorFrames.pact, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

theorem total_group :
    (∀ θ φ : ℝ, totalPlus θ ∘ totalPlus φ = totalPlus (θ + φ)) ∧
    (∀ θ φ : ℝ, totalMinus θ ∘ totalMinus φ = totalMinus (θ + φ)) ∧
    totalPlus 0 = id ∧ totalMinus 0 = id := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ φ
    funext q
    apply (S4NativeSpinBundles.totalSpaceEquiv S4AmbientClifford.Pplus).injective
    apply Subtype.ext
    apply Prod.ext
    · exact RoundS4CyclicGeometry.sphereRotate_add θ φ q.proj
    · change act (U θ) (act (U φ) q.snd.1) = act (U (θ + φ)) q.snd.1
      rw [← act_mul, S4AmbientClifford.spin_rotation.2.1]
  · intro θ φ
    funext q
    apply (S4NativeSpinBundles.totalSpaceEquiv S4AmbientClifford.Pminus).injective
    apply Subtype.ext
    apply Prod.ext
    · exact RoundS4CyclicGeometry.sphereRotate_add θ φ q.proj
    · change act (U θ) (act (U φ) q.snd.1) = act (U (θ + φ)) q.snd.1
      rw [← act_mul, S4AmbientClifford.spin_rotation.2.1]
  · funext q
    apply (S4NativeSpinBundles.totalSpaceEquiv S4AmbientClifford.Pplus).injective
    apply Subtype.ext
    apply Prod.ext
    · exact RoundS4CyclicGeometry.sphereRotate_zero q.proj
    · change act (U 0) q.snd.1 = q.snd.1
      rw [U_zero, act_one]
  · funext q
    apply (S4NativeSpinBundles.totalSpaceEquiv S4AmbientClifford.Pminus).injective
    apply Subtype.ext
    apply Prod.ext
    · exact RoundS4CyclicGeometry.sphereRotate_zero q.proj
    · change act (U 0) q.snd.1 = q.snd.1
      rw [U_zero, act_one]

theorem total_inverse (θ : ℝ) :
    Function.LeftInverse (totalPlus (-θ)) (totalPlus θ) ∧
    Function.RightInverse (totalPlus (-θ)) (totalPlus θ) ∧
    Function.LeftInverse (totalMinus (-θ)) (totalMinus θ) ∧
    Function.RightInverse (totalMinus (-θ)) (totalMinus θ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro q
  · have h := congrFun (total_group.1 (-θ) θ) q
    simpa [Function.comp_def, total_group.2.2.1] using h
  · have h := congrFun (total_group.1 θ (-θ)) q
    simpa [Function.comp_def, total_group.2.2.1] using h
  · have h := congrFun (total_group.2.1 (-θ) θ) q
    simpa [Function.comp_def, total_group.2.2.2] using h
  · have h := congrFun (total_group.2.1 θ (-θ)) q
    simpa [Function.comp_def, total_group.2.2.2] using h

theorem base_periods (p : S4) : R (2 * Real.pi) p = p ∧ R (4 * Real.pi) p = p := by
  have h2 : R (2 * Real.pi) p = p := by
    simpa [RoundS4CyclicGeometry.sphereRotate_zero] using
      RoundS4CyclicGeometry.sphereRotate_period 0 p
  refine ⟨h2, ?_⟩
  have h4 := RoundS4CyclicGeometry.sphereRotate_period (2 * Real.pi) p
  have ha : 2 * Real.pi + 2 * Real.pi = 4 * Real.pi := by ring
  rw [ha] at h4
  exact h4.trans h2

theorem fiber_central_signs :
    (∀ (p : S4) (z : NativePlus p),
      (liftPlus (2 * Real.pi) p z : H4) = -(z : H4) ∧
      (liftPlus (4 * Real.pi) p z : H4) = (z : H4)) ∧
    (∀ (p : S4) (z : NativeMinus p),
      (liftMinus (2 * Real.pi) p z : H4) = -(z : H4) ∧
      (liftMinus (4 * Real.pi) p z : H4) = (z : H4)) := by
  constructor <;> intro p z <;> constructor
  all_goals change act (U _) z.1 = _
  all_goals simp only [U, S4AmbientClifford.spin_rotation.2.2.2.1,
    S4AmbientClifford.spin_rotation.2.2.2.2.1, act_neg, act_one]

private theorem clifford_matrix_intertwine (θ : ℝ) (p : S4) (v : Tangent p) :
    U θ * S4NativeClifford.nativeClifford p v =
      S4NativeClifford.nativeClifford (R θ p)
        ((mfderiv (𝓡 4) (𝓡 4) (R θ) p) v) * U θ := by
  have hi := S4AmbientClifford.spin_rotation.2.2.1 (-θ)
  simp only [neg_neg] at hi
  calc
    _ = (U θ * S4NativeClifford.nativeClifford p v * U (-θ)) * U θ := by
      rw [Matrix.mul_assoc, hi, Matrix.mul_one]
    _ = _ := by rw [S4NativeClifford.native_clifford_contract.2.2 θ p v]

theorem clifford_intertwining :
    (∀ (θ : ℝ) (p : S4) (v : Tangent p) (z : NativePlus p),
      liftMinus θ p (S4NativeSpinBundles.nativeCliffordPlus p v z) =
      S4NativeSpinBundles.nativeCliffordPlus (R θ p)
        ((mfderiv (𝓡 4) (𝓡 4) (R θ) p) v) (liftPlus θ p z)) ∧
    (∀ (θ : ℝ) (p : S4) (v : Tangent p) (z : NativeMinus p),
      liftPlus θ p (S4NativeSpinBundles.nativeCliffordMinus p v z) =
      S4NativeSpinBundles.nativeCliffordMinus (R θ p)
        ((mfderiv (𝓡 4) (𝓡 4) (R θ) p) v) (liftMinus θ p z)) := by
  constructor <;> intro θ p v z <;> apply Subtype.ext
  all_goals
    change act (U θ) (act (S4NativeClifford.nativeClifford p v) z.1) =
      act (S4NativeClifford.nativeClifford (R θ p)
        ((mfderiv (𝓡 4) (𝓡 4) (R θ) p) v)) (act (U θ) z.1)
    rw [← act_mul, ← act_mul, clifford_matrix_intertwine]

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_NATIVE_SPIN_LIFT:FINITE_DRAFT:NOT_PASS"; err.flush

private theorem UN_open : IsOpen S4ProjectorFrames.UN := by
  apply isOpen_lt continuous_const
  exact (PiLp.continuous_apply 2 _ (0 : Fin 5)).comp continuous_subtype_val

private theorem US_open : IsOpen S4ProjectorFrames.US := by
  apply isOpen_lt _ continuous_const
  exact (PiLp.continuous_apply 2 _ (0 : Fin 5)).comp continuous_subtype_val

private theorem matrix_action_contDiff (A : Mat4) :
    ContDiff ℝ ∞ (fun z : H4 => act A z) := by
  apply (contDiff_piLp 2).2
  intro i
  simp only [act, S4ProjectorFrames.pact, PiLp.toLp_apply,
    Matrix.mulVec, dotProduct]
  fun_prop

private theorem frameBackward_contDiff :
    ContDiff ℝ ∞ (fun q : S4NativeSpinBundles.Mat42 × H4 =>
      S4NativeSpinBundles.frameBackward q.1 q.2) := by
  apply (contDiff_piLp 2).2
  intro i
  simp only [S4NativeSpinBundles.frameBackward, PiLp.toLp_apply,
    Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  apply ContDiff.sum
  intro j hj
  have hf : ContDiff ℝ ∞ (fun q : S4NativeSpinBundles.Mat42 × H4 => q.1 j i) := by
    fun_prop
  have hc : ContDiff ℝ ∞ (fun q : S4NativeSpinBundles.Mat42 × H4 => star (q.1 j i)) := by
    simpa [Complex.conjCLE_apply, Function.comp_def] using
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hf
  exact hc.mul (by fun_prop)

section SmoothTarget
variable (P : S4 → Mat4) [A : S4NativeSpinBundles.RealBaseComplexProjectorAtlas P]
local instance : FiberBundle H2 (S4NativeSpinBundles.NativeFiber P) :=
  S4NativeSpinBundles.nativeFiberBundle P A

private theorem total_smoothAt_of_frame
    (θ : ℝ) (f : Bundle.TotalSpace H2 (S4NativeSpinBundles.NativeFiber P) →
      Bundle.TotalSpace H2 (S4NativeSpinBundles.NativeFiber P))
    (hfbase : ∀ q, (f q).proj = R θ q.proj)
    (hffiber : ∀ q, (f q).snd.1 = act (U θ) q.snd.1)
    (hembed : ContMDiff ((𝓡 4).prod 𝓘(ℝ, H2)) ((𝓡 4).prod 𝓘(ℝ, H4)) ∞
      (S4NativeSpinBundles.nativeEmbedding P))
    (F : S4 → S4NativeSpinBundles.Mat42) (V : Set S4) (hV : IsOpen V)
    (hF : ContMDiffOn (𝓡 4) 𝓘(ℝ, S4NativeSpinBundles.Mat42) ∞ F V)
    (e : Bundle.Trivialization H2 (Bundle.TotalSpace.proj :
      Bundle.TotalSpace H2 (S4NativeSpinBundles.NativeFiber P) → S4))
    (hchart : ∀ r, (e r).2 = S4NativeSpinBundles.frameBackward (F r.proj) r.snd.1)
    (q : Bundle.TotalSpace H2 (S4NativeSpinBundles.NativeFiber P))
    (hq : R θ q.proj ∈ V)
    (he : FiberBundle.trivializationAt H2 (S4NativeSpinBundles.NativeFiber P) (R θ q.proj) = e) :
    ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, H2)) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞ f q := by
  have hp : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, H2)) (𝓡 4) ∞
      (fun r : Bundle.TotalSpace H2 (S4NativeSpinBundles.NativeFiber P) => r.proj) q :=
    Bundle.contMDiffAt_proj (S4NativeSpinBundles.NativeFiber P)
  have hr : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, H2)) (𝓡 4) ∞
      (fun r : Bundle.TotalSpace H2 (S4NativeSpinBundles.NativeFiber P) => R θ r.proj) q := by
    simpa [Function.comp_def] using (RoundS4CyclicGeometry.sphereRotate_smooth θ).contMDiffAt.comp q hp
  have hz : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, H2)) 𝓘(ℝ, H4) ∞
      (fun r : Bundle.TotalSpace H2 (S4NativeSpinBundles.NativeFiber P) => r.snd.1) q := by
    exact hembed.contMDiffAt.snd
  have hu : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, H2)) 𝓘(ℝ, H4) ∞
      (fun r : Bundle.TotalSpace H2 (S4NativeSpinBundles.NativeFiber P) => act (U θ) r.snd.1) q := by
    simpa [Function.comp_def] using (matrix_action_contDiff (U θ)).contMDiff.contMDiffAt.comp q hz
  have hframe := (hF.contMDiffAt (hV.mem_nhds hq)).comp q hr
  have hpair : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, H2))
      𝓘(ℝ, S4NativeSpinBundles.Mat42 × H4) ∞
      (fun r : Bundle.TotalSpace H2 (S4NativeSpinBundles.NativeFiber P) =>
        (F (R θ r.proj), act (U θ) r.snd.1)) q := by
    exact hframe.prodMk_space hu
  apply Bundle.contMDiffAt_totalSpace.mpr
  constructor
  · simpa only [hfbase] using hr
  · rw [hfbase, he]
    have hcoord := frameBackward_contDiff.contMDiff.contMDiffAt.comp q hpair
    simpa only [Function.comp_def, hchart, hfbase, hffiber] using hcoord
end SmoothTarget

theorem total_smooth (θ : ℝ) :
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, H2)) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞ (totalPlus θ) ∧
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, H2)) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞ (totalMinus θ) := by
  classical
  constructor <;> intro q
  · by_cases hn : R θ q.proj ∈ S4ProjectorFrames.UN
    · refine total_smoothAt_of_frame S4AmbientClifford.Pplus θ (totalPlus θ)
        (fun _ => rfl) (fun _ => rfl) S4NativeSpinBundles.nativePlus_embedding_smooth
        S4ProjectorFrames.FNplus S4ProjectorFrames.UN UN_open
        S4ProjectorFrames.frame_transition_smoothness.1
        (S4NativeSpinBundles.nativeNorth S4AmbientClifford.Pplus S4NativeSpinBundles.actualPlusAtlas)
        (fun _ => rfl) q hn ?_
      change (if R θ q.proj ∈ S4ProjectorFrames.UN then _ else _) = _
      simp [hn, S4NativeSpinBundles.plusAtlasInstance, S4NativeSpinBundles.minusAtlasInstance]
    · have hs : R θ q.proj ∈ S4ProjectorFrames.US := by
        have h : R θ q.proj ∈ S4ProjectorFrames.UN ∪ S4ProjectorFrames.US := by
          rw [S4NativeSpinBundles.hemisphere_cover]; trivial
        exact h.resolve_left hn
      refine total_smoothAt_of_frame S4AmbientClifford.Pplus θ (totalPlus θ)
        (fun _ => rfl) (fun _ => rfl) S4NativeSpinBundles.nativePlus_embedding_smooth
        S4ProjectorFrames.FSplus S4ProjectorFrames.US US_open
        S4ProjectorFrames.frame_transition_smoothness.2.2.1
        (S4NativeSpinBundles.nativeSouth S4AmbientClifford.Pplus S4NativeSpinBundles.actualPlusAtlas)
        (fun _ => rfl) q hs ?_
      change (if R θ q.proj ∈ S4ProjectorFrames.UN then _ else _) = _
      simp [hn, S4NativeSpinBundles.plusAtlasInstance, S4NativeSpinBundles.minusAtlasInstance]
  · by_cases hn : R θ q.proj ∈ S4ProjectorFrames.UN
    · refine total_smoothAt_of_frame S4AmbientClifford.Pminus θ (totalMinus θ)
        (fun _ => rfl) (fun _ => rfl) S4NativeSpinBundles.nativeMinus_embedding_smooth
        S4ProjectorFrames.FNminus S4ProjectorFrames.UN UN_open
        S4ProjectorFrames.frame_transition_smoothness.2.1
        (S4NativeSpinBundles.nativeNorth S4AmbientClifford.Pminus S4NativeSpinBundles.actualMinusAtlas)
        (fun _ => rfl) q hn ?_
      change (if R θ q.proj ∈ S4ProjectorFrames.UN then _ else _) = _
      simp [hn, S4NativeSpinBundles.plusAtlasInstance, S4NativeSpinBundles.minusAtlasInstance]
    · have hs : R θ q.proj ∈ S4ProjectorFrames.US := by
        have h : R θ q.proj ∈ S4ProjectorFrames.UN ∪ S4ProjectorFrames.US := by
          rw [S4NativeSpinBundles.hemisphere_cover]; trivial
        exact h.resolve_left hn
      refine total_smoothAt_of_frame S4AmbientClifford.Pminus θ (totalMinus θ)
        (fun _ => rfl) (fun _ => rfl) S4NativeSpinBundles.nativeMinus_embedding_smooth
        S4ProjectorFrames.FSminus S4ProjectorFrames.US US_open
        S4ProjectorFrames.frame_transition_smoothness.2.2.2.1
        (S4NativeSpinBundles.nativeSouth S4AmbientClifford.Pminus S4NativeSpinBundles.actualMinusAtlas)
        (fun _ => rfl) q hs ?_
      change (if R θ q.proj ∈ S4ProjectorFrames.UN then _ else _) = _
      simp [hn, S4NativeSpinBundles.plusAtlasInstance, S4NativeSpinBundles.minusAtlasInstance]

run_cmd do let err ← IO.getStderr; err.putStrLn "S4_NATIVE_SPIN_LIFT:SOURCE_EOF:NOT_PASS"; err.flush

end KnotHolonomy.ProofExecution20261113.S4NativeSpinLift
