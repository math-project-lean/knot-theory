import KnotHolonomy.ProofExecution20261113.OriginalTheActualTargetCarriesOneCompactEquivariantSurgery

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped Topology ContDiff Manifold BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 183000
set_option maxHeartbeats 1510000000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013.ASDSectors
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDLinearizationToNativeFredholm
open WithLp

namespace KnotHolonomy.ProofExecution20261113.OriginalOnlyTheSignedRowsBeforeCuttingAreNeeded

universe u

private theorem unpack_pair.{v₁, v₂} {X : Type v₁} {Y : Type v₂}
    {R : X → Y → Prop} {G : Prop} (h : ∃ x y, R x y) (k : ∀ x y, R x y → G) : G :=
  Exists.elim h fun x hx => Exists.elim hx (k x)

private theorem unpack_triple.{v₁, v₂, v₃} {X : Type v₁} {Y : Type v₂} {Z : Type v₃}
    {R : X → Y → Z → Prop} {G : Prop}
    (h : ∃ x y z, R x y z) (k : ∀ x y z, R x y z → G) : G :=
  Exists.elim h fun x hx => unpack_pair hx (k x)

private theorem with_three {A B C Tail Goal : Prop} (h : A ∧ B ∧ C ∧ Tail)
    (k : A → B → C → Tail → Goal) : Goal :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2

private theorem after_three {A B C Tail : Prop} (h : A ∧ B ∧ C ∧ Tail) : Tail :=
  h.2.2.2

private theorem with_five {A B C D E Tail Goal : Prop} (h : A ∧ B ∧ C ∧ D ∧ E ∧ Tail)
    (k : A → B → C → D → E → Tail → Goal) : Goal :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2


theorem only_the_signed_rows_before_cutting_are_needed :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let E := S.bundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let φ := S.weight
    ∀ j : ASDAdjoint.CovariantTensor E 0,
      (∀ᵐ q ∂μ, ‖j q 0‖ = 1) →
      let g := S.metricData.metric
      let ad := ASDAdjoint.AdjointModel
      let m := S.order
      let X := originalNativeSobolevSubmodule S 1 m
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
      let enc := fun x : X =>
        (⟨x.val, by
          rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m]
          exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m)
      let PhysOne := fun (x : X) (U : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
          S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
      ∀ (ρ : ℂ → X →L[ℝ] X),
      Continuous (fun p : Circle × X => ρ p.1 p.2) →
      (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
      let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩
      let R₁ := ρ w₀
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (j q 0) t)) +
            (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
      (∀ x D D', PhysOne x D → PhysOne (R₁ x) D' →
        ∀ᵐ q ∂μ, ∀ v, rot q (D q ![v]) (D' q ![v])) →
      ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let V := originalNativeSobolevSubmodule S 0 (m-1);
      ∀ (B : X →L[ℝ] X →L[ℝ] Y)
        (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
        (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
          (∀ (p z : X) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ad g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) →
      (∀ x z, B x z = B z x) →
      ∀ (T : X →L[ℝ] Y) (f : Y) (Λ : V →L[ℝ] ℝ),
      let P₁ := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R₁.comp R₁)
      let J₁ := R₁.comp P₁
      (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P₁ x + (w*w).re • P₁ x + (w*w).im • J₁ x) →
      (let read := fun (y : Y) (p : P) => targetFrame p (Aall y p);
            ∃ q : Y →L[ℝ] V,
              (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) ∧
                    (∀ x, R₁ (R₁ (R₁ (R₁ x))) = x) ∧
                    (∀ x, R₁ (R₁ x) = x → R₁ x = x) ∧
                    ∃ u : P → NativePointRows →ₗ[ℝ] NativePointRows,
                    let Z := Filter.Germ (ae μ) NativePointRows
                    ∃ (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
                    let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U)
                    let K := U.comp Q
                    Function.Injective ι ∧
                    (∀ y, ι y = ↑(read y)) ∧
                    (∀ g : P → NativePointRows, U (↑g) = ↑(fun q => u q (g q))) ∧
                    (∀ x, ι (T (R₁ x)) = U (ι (T x))) ∧
                    (∀ x z, ι (B (R₁ x) (R₁ z)) = U (ι (B x z))) ∧
                    (∀ x, P₁ (P₁ x) = P₁ x) ∧
                    (∀ x, P₁ (J₁ x) = J₁ x) ∧
                    (∀ x, J₁ (P₁ x) = J₁ x) ∧
                    (∀ x, J₁ (J₁ x) = -P₁ x) ∧
                    (∀ x, ι (T (P₁ x)) = Q (ι (T x))) ∧
                    (∀ x, ι (T (J₁ x)) = K (ι (T x))) ∧
                    Q (ι f) = 0 ∧ K (ι f) = 0 ∧
                    (∀ p z, P₁ p = 0 → Q (ι (B p z)) = ι (B p (P₁ z)) ∧
                      K (ι (B p z)) = ι (B p (J₁ z))) ∧
              let pairs₀ : Set (Y × Y) :=
                {v | ∃ p z : X, P₁ p = 0 ∧ v = (-B p (J₁ z), B p (P₁ z))}
              let ell := Λ.toLinearMap.comp q.toLinearMap;
              (∀ x, ell (T x) = 0) ∧ 0 < ell f ∧
              let V₁ := WithLp 2 (X × ℝ)
              ∃ D : V₁ →L[ℝ] Y, ∃ P' J' : V₁ →L[ℝ] V₁,
                (∀ v : V₁, D v = T (ofLp v).1 + (ofLp v).2 • f) ∧
                (∀ v : V₁, P' v = toLp 2 (P₁ (ofLp v).1, 0)) ∧
                (∀ v : V₁, J' v = toLp 2 (J₁ (ofLp v).1, 0)) ∧
              ∃ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ pairs₀) ∧
              D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤ ∧
              let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
              let H := Submodule.span ℝ targets
              ∃ L : V₁ →L[ℝ] Y,
                (∀ v, L v ∈ H) ∧ IsCompactOperator (L : V₁ → Y) ∧
                (D + L).IsFredholm ∧ (D + L).index = 2 ∧
                (∀ v, P' v = 0 → L v = 0) ∧
                (∀ v, ι (L (P' v)) = Q (ι (L v))) ∧
                (∀ v, ι (L (J' v)) = K (ι (L v))) ∧
                (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) ∧
                Function.Surjective (D + L) ∧ Module.finrank ℝ (D + L).ker = 2 ∧
                (∀ (v : V₁) (c s : ℝ), ι (L (v - P' v + c • P' v + s • J' v)) =
                  c • ι (L v) + s • K (ι (L v))) ∧
                (∀ v : V₁, L v = L (toLp 2 ((ofLp v).1, 0))) ∧
                (∀ v, ell (L v) = 0) ∧
                (∀ v : V₁, ell ((D + L) v) = 0 → (ofLp v).2 = 0) ∧
                (∀ v, (D + L) v = 0 →
                  (WithLp.ofLp v).2 = 0 ∧ (WithLp.ofLp (J' v)).2 = 0) ∧
                (∀ v, (D + L) v = 0 → J' (J' v) = -v) ∧
                (∀ v, (D + L) v = 0 → v ≠ 0 → J' v ≠ 0)) →
      ∃ q : Y →L[ℝ] V,
      (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) ∧
      let readRows := fun (y : Y) (p : P) => targetFrame p (Aall y p)
      let Zg := Filter.Germ (ae μ) NativePointRows
      ∃ (ι : Y →ₗ[ℝ] Zg) (Uturn : Zg →ₗ[ℝ] Zg),
      let Q : Zg →ₗ[ℝ] Zg := (1 / 2 : ℝ) • ((LinearMap.id : Zg →ₗ[ℝ] Zg) - Uturn.comp Uturn)
      let Kturn := Uturn.comp Q
      Function.Injective ι ∧
      (∀ y, ι y = ↑(readRows y)) ∧
      (∀ x, ι (T (R₁ x)) = Uturn (ι (T x))) ∧
      (∀ x z, ι (B (R₁ x) (R₁ z)) = Uturn (ι (B x z))) ∧
      let V₁ := WithLp 2 (X × ℝ)
      let ellRow := Λ.toLinearMap.comp q.toLinearMap
      ∃ (f : Y) (Daug : V₁ →L[ℝ] Y) (P' J' : V₁ →L[ℝ] V₁),
      (∀ v : V₁, Daug v = T (ofLp v).1 + (ofLp v).2 • f) ∧
      (∀ v : V₁, P' v = toLp 2 (P₁ (ofLp v).1, 0)) ∧
      (∀ v : V₁, J' v = toLp 2 (J₁ (ofLp v).1, 0)) ∧
      ∃ L : V₁ →L[ℝ] Y,
      IsCompactOperator (L : WithLp 2 (X × ℝ) → Y) ∧
      (∃ pairs : List (Y × Y),
        (∀ p ∈ pairs, ∃ a z : X, P₁ a = 0 ∧ p = (-B a (J₁ z), B a (P₁ z))) ∧
        ∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) ∧
      (∀ v, P' v = 0 → L v = 0) ∧
      ((∀ v, ι (L (P' v)) = Q (ι (L v))) ∧
       (∀ v, ι (L (J' v)) = Kturn (ι (L v))) ∧
       (∀ v : V₁, ellRow ((Daug + L) v) = 0 → (ofLp v).2 = 0)) ∧
      (∀ x z, q (B x z) = 0) ∧
      (∀ v, q (L v) = 0) ∧
      ∃ Tcorr : X →L[ℝ] Y,
      (∀ a, Tcorr a = T a + L (WithLp.toLp 2 (a, (0 : ℝ)))) ∧
      Tcorr.range = (Λ.comp q).ker ∧ Module.finrank ℝ Tcorr.ker = 2 ∧
      (∀ a, Tcorr a = 0 → P₁ a = a ∧ Tcorr (J₁ a) = 0) := by
  intro K disk ν omega S hG G P E μ φ j hjNorm g ad m X Tensor enc PhysOne ρ hρ hmul w₀ R₁ rot hrot
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro Y hY V B Aall targetFrame hslots hbr
    hsym T f Λ P₁ J₁ hform htest
  exact
    Exists.elim htest fun q hqData =>
    with_three hqData fun hqRead hRfour hRfixed hTurns =>
    unpack_triple hTurns fun _ ι Uturn hTurn =>
    with_five hTurn fun hiota hreadRows _ hturnT hturnB hproj =>
    ⟨q, hqRead, ι, Uturn, hiota, hreadRows, hturnT, hturnB,
      have hplane := after_three (after_three (after_three hproj));
      unpack_triple hplane.2.2 fun Daug P' J' hj' =>
      with_three hj' fun hDaug hPaug hJaug hPairsData =>
      ⟨f, Daug, P', J', hDaug, hPaug, hJaug,
        Exists.elim hPairsData fun pairs hpairs =>
        Exists.elim hpairs.2.2 fun Laug hLaug =>
        with_five hLaug fun hspan hcompact _ _ hvanish hrotL =>
        ⟨Laug, hcompact, ⟨pairs, hpairs.1, hspan⟩, hvanish,
          with_five hrotL fun hQ hK hkernel hsurj hdim hrest =>
          have hlast := (after_three hrest).1;
          ⟨⟨hQ, hK, hlast⟩,
            have hsurgery :=
              OriginalTheActualTargetCarriesOneCompactEquivariantSurgery.the_actual_target_carries_one_compact_equivariant_surgery
                S hG j hjNorm ρ hρ hmul hrot Y hY B Aall targetFrame
                hslots hbr hsym T f Λ q hqRead
                hRfour hRfixed ι Uturn hiota hturnT hturnB
                hform hplane.1 hplane.2.1
                Daug P' J' hDaug hPaug hJaug pairs hpairs.1 Laug hcompact
                hspan hvanish hQ hK hkernel hsurj hdim;
            ⟨hsurgery.1, hsurgery.2.1,
              Exists.elim hsurgery.2.2 fun Tcorr hcData =>
              with_three hcData.2 fun hcorr hrange hdimT hstable =>
              ⟨Tcorr, hcorr, hrange, hdimT, hstable.1⟩⟩⟩⟩⟩⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let E := S.bundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let φ := S.weight
    ∀ j : ASDAdjoint.CovariantTensor E 0,
      (∀ᵐ q ∂μ, ‖j q 0‖ = 1) →
      let g := S.metricData.metric
      let ad := ASDAdjoint.AdjointModel
      let m := S.order
      let X := originalNativeSobolevSubmodule S 1 m
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
      let enc := fun x : X =>
        (⟨x.val, by
          rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m]
          exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m)
      let PhysOne := fun (x : X) (U : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
          S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
      ∀ (ρ : ℂ → X →L[ℝ] X),
      Continuous (fun p : Circle × X => ρ p.1 p.2) →
      (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
      let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩
      let R₁ := ρ w₀
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (j q 0) t)) +
            (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
      (∀ x D D', PhysOne x D → PhysOne (R₁ x) D' →
        ∀ᵐ q ∂μ, ∀ v, rot q (D q ![v]) (D' q ![v])) →
      ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let V := originalNativeSobolevSubmodule S 0 (m-1);
      ∀ (B : X →L[ℝ] X →L[ℝ] Y)
        (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
        (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
          (∀ (p z : X) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ad g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) →
      (∀ x z, B x z = B z x) →
      ∀ (T : X →L[ℝ] Y) (f : Y) (Λ : V →L[ℝ] ℝ),
      let P₁ := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R₁.comp R₁)
      let J₁ := R₁.comp P₁
      (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P₁ x + (w*w).re • P₁ x + (w*w).im • J₁ x) →
      (let read := fun (y : Y) (p : P) => targetFrame p (Aall y p);
            ∃ q : Y →L[ℝ] V,
              (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) ∧
                    (∀ x, R₁ (R₁ (R₁ (R₁ x))) = x) ∧
                    (∀ x, R₁ (R₁ x) = x → R₁ x = x) ∧
                    ∃ u : P → NativePointRows →ₗ[ℝ] NativePointRows,
                    let Z := Filter.Germ (ae μ) NativePointRows
                    ∃ (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
                    let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U)
                    let K := U.comp Q
                    Function.Injective ι ∧
                    (∀ y, ι y = ↑(read y)) ∧
                    (∀ g : P → NativePointRows, U (↑g) = ↑(fun q => u q (g q))) ∧
                    (∀ x, ι (T (R₁ x)) = U (ι (T x))) ∧
                    (∀ x z, ι (B (R₁ x) (R₁ z)) = U (ι (B x z))) ∧
                    (∀ x, P₁ (P₁ x) = P₁ x) ∧
                    (∀ x, P₁ (J₁ x) = J₁ x) ∧
                    (∀ x, J₁ (P₁ x) = J₁ x) ∧
                    (∀ x, J₁ (J₁ x) = -P₁ x) ∧
                    (∀ x, ι (T (P₁ x)) = Q (ι (T x))) ∧
                    (∀ x, ι (T (J₁ x)) = K (ι (T x))) ∧
                    Q (ι f) = 0 ∧ K (ι f) = 0 ∧
                    (∀ p z, P₁ p = 0 → Q (ι (B p z)) = ι (B p (P₁ z)) ∧
                      K (ι (B p z)) = ι (B p (J₁ z))) ∧
              let pairs₀ : Set (Y × Y) :=
                {v | ∃ p z : X, P₁ p = 0 ∧ v = (-B p (J₁ z), B p (P₁ z))}
              let ell := Λ.toLinearMap.comp q.toLinearMap;
              (∀ x, ell (T x) = 0) ∧ 0 < ell f ∧
              let V₁ := WithLp 2 (X × ℝ)
              ∃ D : V₁ →L[ℝ] Y, ∃ P' J' : V₁ →L[ℝ] V₁,
                (∀ v : V₁, D v = T (ofLp v).1 + (ofLp v).2 • f) ∧
                (∀ v : V₁, P' v = toLp 2 (P₁ (ofLp v).1, 0)) ∧
                (∀ v : V₁, J' v = toLp 2 (J₁ (ofLp v).1, 0)) ∧
              ∃ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ pairs₀) ∧
              D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤ ∧
              let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
              let H := Submodule.span ℝ targets
              ∃ L : V₁ →L[ℝ] Y,
                (∀ v, L v ∈ H) ∧ IsCompactOperator (L : V₁ → Y) ∧
                (D + L).IsFredholm ∧ (D + L).index = 2 ∧
                (∀ v, P' v = 0 → L v = 0) ∧
                (∀ v, ι (L (P' v)) = Q (ι (L v))) ∧
                (∀ v, ι (L (J' v)) = K (ι (L v))) ∧
                (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) ∧
                Function.Surjective (D + L) ∧ Module.finrank ℝ (D + L).ker = 2 ∧
                (∀ (v : V₁) (c s : ℝ), ι (L (v - P' v + c • P' v + s • J' v)) =
                  c • ι (L v) + s • K (ι (L v))) ∧
                (∀ v : V₁, L v = L (toLp 2 ((ofLp v).1, 0))) ∧
                (∀ v, ell (L v) = 0) ∧
                (∀ v : V₁, ell ((D + L) v) = 0 → (ofLp v).2 = 0) ∧
                (∀ v, (D + L) v = 0 →
                  (WithLp.ofLp v).2 = 0 ∧ (WithLp.ofLp (J' v)).2 = 0) ∧
                (∀ v, (D + L) v = 0 → J' (J' v) = -v) ∧
                (∀ v, (D + L) v = 0 → v ≠ 0 → J' v ≠ 0)) →
      ∃ q : Y →L[ℝ] V,
      (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) ∧
      let readRows := fun (y : Y) (p : P) => targetFrame p (Aall y p)
      let Zg := Filter.Germ (ae μ) NativePointRows
      ∃ (ι : Y →ₗ[ℝ] Zg) (Uturn : Zg →ₗ[ℝ] Zg),
      let Q : Zg →ₗ[ℝ] Zg := (1 / 2 : ℝ) • ((LinearMap.id : Zg →ₗ[ℝ] Zg) - Uturn.comp Uturn)
      let Kturn := Uturn.comp Q
      Function.Injective ι ∧
      (∀ y, ι y = ↑(readRows y)) ∧
      (∀ x, ι (T (R₁ x)) = Uturn (ι (T x))) ∧
      (∀ x z, ι (B (R₁ x) (R₁ z)) = Uturn (ι (B x z))) ∧
      let V₁ := WithLp 2 (X × ℝ)
      let ellRow := Λ.toLinearMap.comp q.toLinearMap
      ∃ (f : Y) (Daug : V₁ →L[ℝ] Y) (P' J' : V₁ →L[ℝ] V₁),
      (∀ v : V₁, Daug v = T (ofLp v).1 + (ofLp v).2 • f) ∧
      (∀ v : V₁, P' v = toLp 2 (P₁ (ofLp v).1, 0)) ∧
      (∀ v : V₁, J' v = toLp 2 (J₁ (ofLp v).1, 0)) ∧
      ∃ L : V₁ →L[ℝ] Y,
      IsCompactOperator (L : WithLp 2 (X × ℝ) → Y) ∧
      (∃ pairs : List (Y × Y),
        (∀ p ∈ pairs, ∃ a z : X, P₁ a = 0 ∧ p = (-B a (J₁ z), B a (P₁ z))) ∧
        ∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) ∧
      (∀ v, P' v = 0 → L v = 0) ∧
      ((∀ v, ι (L (P' v)) = Q (ι (L v))) ∧
       (∀ v, ι (L (J' v)) = Kturn (ι (L v))) ∧
       (∀ v : V₁, ellRow ((Daug + L) v) = 0 → (ofLp v).2 = 0)) ∧
      (∀ x z, q (B x z) = 0) ∧
      (∀ v, q (L v) = 0) ∧
      ∃ Tcorr : X →L[ℝ] Y,
      (∀ a, Tcorr a = T a + L (WithLp.toLp 2 (a, (0 : ℝ)))) ∧
      Tcorr.range = (Λ.comp q).ker ∧ Module.finrank ℝ Tcorr.ker = 2 ∧
      (∀ a, Tcorr a = 0 → P₁ a = a ∧ Tcorr (J₁ a) = 0) := only_the_signed_rows_before_cutting_are_needed.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnlyTheSignedRowsBeforeCuttingAreNeeded
