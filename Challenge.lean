module

public import Mathlib

@[expose] public section

/-! Independent source-definition surface for the exact advertised obligations.
Computational definitions retain their full source bodies. Only the advertised
theorems contain deliberate holes. Solution never imports this module. -/
noncomputable section
open scoped BigOperators Topology
open Classical Filter Function Set
/- Literal source instance subterms; projection templates take explicit arguments.
   Local syntax only: no proof rewriting, new data declaration or hidden input. -/
local notation "c5AnalyticRealId" =>
  (@RingHom.id Real (@Semiring.toNonAssocSemiring Real (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring
  Real (@Field.toSemifield Real (@NormedField.toField Real (@NontriviallyNormedField.toNormedField Real
  (@DenselyNormedField.toNontriviallyNormedField Real Real.denselyNormedField))))))))
local notation "c5AnalyticRealModule" =>
  (@Semiring.toModule Real (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring Real (@Field.toSemifield
  Real (@NormedField.toField Real (@NontriviallyNormedField.toNormedField Real
  (@DenselyNormedField.toNontriviallyNormedField Real Real.denselyNormedField)))))))
local notation "c5AnalyticRealSemiring" =>
  (@CommSemiring.toSemiring Real (@Semifield.toCommSemiring Real (@Field.toSemifield Real (@NormedField.toField
  Real (@NontriviallyNormedField.toNormedField Real (@DenselyNormedField.toNontriviallyNormedField Real
  Real.denselyNormedField))))))
local notation "c5RealTopology" =>
  (@UniformSpace.toTopologicalSpace Real (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace))
local notation "c5RealGroupAddMonoid" =>
  (@AddCommGroup.toAddCommMonoid Real Real.instAddCommGroup)
local notation "c5DomainTopology" "(" E "," inst ")" =>
  (@UniformSpace.toTopologicalSpace E (@PseudoMetricSpace.toUniformSpace E
  (@SeminormedAddCommGroup.toPseudoMetricSpace E (@NormedAddCommGroup.toSeminormedAddCommGroup E inst))))
local notation "c5DomainModule" "(" E "," inst "," inst_1 ")" =>
  (@NormedSpace.toModule Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup E inst) inst_1)
local notation "c5DomainAddMonoid" "(" E "," inst ")" =>
  (@AddCommGroup.toAddCommMonoid E (@NormedAddCommGroup.toAddCommGroup E inst))
local notation "c5DomainSeminorm" "(" E "," inst ")" =>
  (@NormedAddCommGroup.toSeminormedAddCommGroup E inst)
local notation "c5DomainGroup" "(" E "," inst ")" =>
  (@NormedAddCommGroup.toAddCommGroup E inst)
local notation "c5AnalyticForm" "(" E "," inst "," inst_1 ")" =>
  (@ContinuousLinearMap Real Real c5AnalyticRealSemiring c5AnalyticRealSemiring c5AnalyticRealId E
  c5DomainTopology(E, inst) c5DomainAddMonoid(E, inst) Real c5RealTopology c5RealGroupAddMonoid
  c5DomainModule(E, inst, inst_1) c5AnalyticRealModule)
/- Closed literal source instance spellings for the finite Real parents. -/
local notation "m5RealId" => (@RingHom.id Real (@Semiring.toNonAssocSemiring Real Real.semiring))
local notation "m5RealModule" => (@Semiring.toModule Real Real.semiring)

/- Literal source finite-vector instances; k is an explicit source dimension. -/
local notation "m5VectorTopology" "(" k ")" =>
  (@Pi.topologicalSpace (Fin k) (fun a => Real) fun i => c5RealTopology)
local notation "m5VectorAddMonoid" "(" k ")" =>
  (@Pi.addCommMonoid (Fin k) (fun a => Real) fun i => Real.instAddCommMonoid)
local notation "m5VectorModule" "(" k ")" =>
  (@Pi.Function.module (Fin k) Real Real Real.semiring Real.instAddCommMonoid m5RealModule)
namespace Chapter02
abbrev RealVector (n : ℕ) := Fin n → ℝ

abbrev IntVector (m : ℕ) := Fin m → ℤ

def IsMinimizer {A : Type*} (S : Set A) (f : A → ℝ) (x : A) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, f x ≤ f y
end Chapter02
namespace Chapter02
open scoped BigOperators
abbrev Point (n m : ℕ) := RealVector n × RealVector m

def LinearForm {n m : ℕ} (a : RealVector n) (b : RealVector m) (p : Point n m) : ℝ :=
  (∑ i, a i * p.1 i) + ∑ i, b i * p.2 i
end Chapter02
namespace Chapter02
open scoped BigOperators Topology
open Filter Set
def affinePolyhedron {n r : ℕ}
    (a : Fin r → RealVector n →L[ℝ] ℝ) (b : Fin r → ℝ) : Set (RealVector n) :=
  {x | ∀ i, a i x ≤ b i}
end Chapter02
namespace Chapter02
open scoped BigOperators
open Set
def weightedX {n s : ℕ} : RealVector (n+s) →L[ℝ] RealVector n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i.castAdd s)

def weightedV {n s : ℕ} : RealVector (n+s) →L[ℝ] RealVector s :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (j.natAdd n)

def weightedInsert {n s : ℕ} (x : RealVector n) (v : RealVector s) : RealVector (n+s) :=
  Fin.addCases x v

def weightedLiftRows {n h s : ℕ} (hard : Fin h → RealVector n → ℝ)
    (soft : Fin s → RealVector n → ℝ) : Fin (h+(s+s)) → RealVector (n+s) → ℝ :=
  Fin.addCases (fun j q => hard j (weightedX q))
    (Fin.addCases (fun j q => soft j (weightedX q)-weightedV q j)
      (fun j q => -weightedV q j))

def weightedLiftObjective {n s : ℕ} (w : Fin s → ℝ) : RealVector (n+s) →L[ℝ] ℝ :=
  ∑ j, w j • (ContinuousLinearMap.proj (j.natAdd n))

structure PSCData (p q m l s nw nv : ℕ) where
  a : RealVector p →L[ℝ] ℝ
  c : RealVector m →L[ℝ] ℝ
  r : RealVector q → ℝ
  C : Fin l → RealVector m →L[ℝ] ℝ
  D : Fin l → RealVector p →L[ℝ] ℝ
  t : Fin l → RealVector q → ℝ
  E : Fin s → RealVector m →L[ℝ] ℝ
  F : Fin s → RealVector p →L[ℝ] ℝ
  G : Fin s → RealVector q →L[ℝ] ℝ
  b : Fin s → ℝ
  Wrow : Fin nw → RealVector p →L[ℝ] ℝ
  Wbound : Fin nw → ℝ
  Vrow : Fin nv → RealVector q →L[ℝ] ℝ
  Vbound : Fin nv → ℝ
  Y : Set (RealVector m)
end Chapter02
/- Literal source scalar-valued continuous linear form type. -/
local notation "m5ScalarRow" "(" k ")" =>
  (@ContinuousLinearMap Real Real Real.semiring Real.semiring m5RealId (Chapter02.RealVector k)
    m5VectorTopology(k) m5VectorAddMonoid(k) Real c5RealTopology Real.instAddCommMonoid
    m5VectorModule(k) m5RealModule)

namespace Chapter02.PSCData
open scoped BigOperators
open Set
variable {p q m l s nw nv : ℕ}
def W (d : PSCData p q m l s nw nv) : Set (RealVector p) :=
  affinePolyhedron d.Wrow d.Wbound

def V (d : PSCData p q m l s nw nv) : Set (RealVector q) :=
  affinePolyhedron d.Vrow d.Vbound

def objective (d : PSCData p q m l s nw nv)
    (w : RealVector p) (v : RealVector q) (y : RealVector m) : ℝ :=
  d.a w + d.r v + d.c y

def nonlinear (d : PSCData p q m l s nw nv) (j : Fin l)
    (w : RealVector p) (v : RealVector q) (y : RealVector m) : ℝ :=
  d.C j y + d.D j w + d.t j v

def coupling (d : PSCData p q m l s nw nv) (i : Fin s)
    (w : RealVector p) (v : RealVector q) (y : RealVector m) : ℝ :=
  d.E i y + d.F i w + d.G i v - d.b i

/- Completed exact source compiler proof; auxiliary only. -/
theorem fiberRows._proof_1 : @ContinuousAdd.{0} Real (@UniformSpace.toTopologicalSpace.{0} Real
  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) (@Distrib.toAdd.{0} Real
  (@NonUnitalNonAssocSemiring.toDistrib.{0} Real (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
  (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))))) := by
  infer_instance

/- Completed exact source compiler proof; auxiliary only. -/
theorem fiberRows._proof_2 : @RingHomCompTriple.{0, 0, 0} Real Real Real Real.semiring Real.semiring Real.semiring
  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) (@RingHom.id.{0} Real
  (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real
  Real.semiring)) := by
  infer_instance

def fiberRows : {p q m l s nw nv : Nat} → Chapter02.PSCData p q m l s nw nv → Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd
  Nat instAddNat) s (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) nw nv)) → @ContinuousLinearMap Real Real
  Real.semiring Real.semiring m5RealId (Chapter02.RealVector (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q))
  m5VectorTopology((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5VectorAddMonoid((@HAdd.hAdd Nat Nat Nat
  (@instHAdd Nat instAddNat) p q)) Real c5RealTopology Real.instAddCommMonoid m5VectorModule((@HAdd.hAdd Nat Nat Nat
  (@instHAdd Nat instAddNat) p q)) m5RealModule :=
  ( fun {p q m l s nw nv} d i => @Fin.addCases s (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) nw nv) (fun x =>
  @ContinuousLinearMap Real Real Real.semiring Real.semiring m5RealId (Chapter02.RealVector (@HAdd.hAdd Nat Nat Nat
  (@instHAdd Nat instAddNat) p q)) m5VectorTopology((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q))
  m5VectorAddMonoid((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) Real c5RealTopology Real.instAddCommMonoid
  m5VectorModule((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5RealModule) (fun i => @HAdd.hAdd
  m5ScalarRow((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5ScalarRow((@HAdd.hAdd Nat Nat Nat (@instHAdd
  Nat instAddNat) p q)) m5ScalarRow((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) (@instHAdd
  m5ScalarRow((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) (@ContinuousLinearMap.add Real Real Real.semiring
  Real.semiring m5RealId (Chapter02.RealVector (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q))
  m5VectorTopology((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5VectorAddMonoid((@HAdd.hAdd Nat Nat Nat
  (@instHAdd Nat instAddNat) p q)) Real c5RealTopology Real.instAddCommMonoid m5VectorModule((@HAdd.hAdd Nat Nat Nat
  (@instHAdd Nat instAddNat) p q)) m5RealModule Chapter02.PSCData.fiberRows._proof_1)) (@ContinuousLinearMap.comp Real
  Real Real Real.semiring Real.semiring Real.semiring m5RealId m5RealId m5RealId (Chapter02.RealVector (@HAdd.hAdd Nat
  Nat Nat (@instHAdd Nat instAddNat) p q)) m5VectorTopology((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q))
  m5VectorAddMonoid((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) (Chapter02.RealVector p)
  m5VectorTopology(p) m5VectorAddMonoid(p) Real c5RealTopology Real.instAddCommMonoid m5VectorModule((@HAdd.hAdd Nat Nat
  Nat (@instHAdd Nat instAddNat) p q)) m5VectorModule(p) m5RealModule Chapter02.PSCData.fiberRows._proof_2
  (@Chapter02.PSCData.F p q m l s nw nv d i) (@Chapter02.weightedX p q)) (@ContinuousLinearMap.comp Real Real Real
  Real.semiring Real.semiring Real.semiring m5RealId m5RealId m5RealId (Chapter02.RealVector (@HAdd.hAdd Nat Nat Nat
  (@instHAdd Nat instAddNat) p q)) m5VectorTopology((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q))
  m5VectorAddMonoid((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) (Chapter02.RealVector q)
  m5VectorTopology(q) m5VectorAddMonoid(q) Real c5RealTopology Real.instAddCommMonoid m5VectorModule((@HAdd.hAdd Nat Nat
  Nat (@instHAdd Nat instAddNat) p q)) m5VectorModule(q) m5RealModule Chapter02.PSCData.fiberRows._proof_2
  (@Chapter02.PSCData.G p q m l s nw nv d i) (@Chapter02.weightedV p q))) (fun i => @Fin.addCases nw nv (fun x =>
  @ContinuousLinearMap Real Real Real.semiring Real.semiring m5RealId (Chapter02.RealVector (@HAdd.hAdd Nat Nat Nat
  (@instHAdd Nat instAddNat) p q)) m5VectorTopology((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q))
  m5VectorAddMonoid((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) Real c5RealTopology Real.instAddCommMonoid
  m5VectorModule((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5RealModule) (fun i =>
  @ContinuousLinearMap.comp Real Real Real Real.semiring Real.semiring Real.semiring m5RealId m5RealId m5RealId
  (Chapter02.RealVector (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5VectorTopology((@HAdd.hAdd Nat Nat
  Nat (@instHAdd Nat instAddNat) p q)) m5VectorAddMonoid((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q))
  (Chapter02.RealVector p) m5VectorTopology(p) m5VectorAddMonoid(p) Real c5RealTopology Real.instAddCommMonoid
  m5VectorModule((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5VectorModule(p) m5RealModule
  Chapter02.PSCData.fiberRows._proof_2 (@Chapter02.PSCData.Wrow p q m l s nw nv d i) (@Chapter02.weightedX p q)) (fun i
  => @ContinuousLinearMap.comp Real Real Real Real.semiring Real.semiring Real.semiring m5RealId m5RealId m5RealId
  (Chapter02.RealVector (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5VectorTopology((@HAdd.hAdd Nat Nat
  Nat (@instHAdd Nat instAddNat) p q)) m5VectorAddMonoid((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q))
  (Chapter02.RealVector q) m5VectorTopology(q) m5VectorAddMonoid(q) Real c5RealTopology Real.instAddCommMonoid
  m5VectorModule((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5VectorModule(q) m5RealModule
  Chapter02.PSCData.fiberRows._proof_2 (@Chapter02.PSCData.Vrow p q m l s nw nv d i) (@Chapter02.weightedV p q)) i) i )
def fiberBounds (d : PSCData p q m l s nw nv) (y : RealVector m) :
    Fin (s+(nw+nv)) → ℝ :=
  Fin.addCases (fun i => d.b i-d.E i y) (Fin.addCases d.Wbound d.Vbound)

def affineFiber (d : PSCData p q m l s nw nv) (y : RealVector m) :
    Set (RealVector (p+q)) := affinePolyhedron d.fiberRows (d.fiberBounds y)

def fiberObjective (d : PSCData p q m l s nw nv) (y : RealVector m)
    (z : RealVector (p+q)) : ℝ := d.objective (weightedX z) (weightedV z) y

def fiberNonlinear (d : PSCData p q m l s nw nv) (y : RealVector m)
    (j : Fin l) (z : RealVector (p+q)) : ℝ :=
  d.nonlinear j (weightedX z) (weightedV z) y

def fiberFeasible (d : PSCData p q m l s nw nv) (y : RealVector m) :
    Set (RealVector (p+q)) := {z ∈ d.affineFiber y | ∀ j, d.fiberNonlinear y j z ≤ 0}
end Chapter02.PSCData
namespace Chapter02
open scoped BigOperators
open Set
variable {p q m l s nw nv : ℕ}
structure PSCAnchor (d : PSCData p q m l s nw nv) where
  w : RealVector p
  v : RealVector q
  y : RealVector m
  Dr : RealVector q →L[ℝ] ℝ
  Dt : Fin l → RealVector q →L[ℝ] ℝ
  lambda : Fin l → ℝ
  mu : Fin s → ℝ
  nuW : Fin nw → ℝ
  nuV : Fin nv → ℝ

/- Completed exact source compiler proof; auxiliary only. -/
theorem PSCAnchor.normalW._proof_1 : @SMulCommClass.{0, 0, 0} Real Real Real (@Algebra.toSMul.{0, 0} Real Real
  Real.instCommSemiring (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring) (@Algebra.id.{0} Real
  Real.instCommSemiring)) (@instSMulOfMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real
  (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) := by
  infer_instance

/- Completed exact source compiler proof; auxiliary only. -/
theorem PSCAnchor.normalW._proof_2 : @ContinuousConstSMul.{0, 0} Real Real (@UniformSpace.toTopologicalSpace.{0} Real
  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) (@instSMulOfMul.{0} Real Real.instMul) := by
  infer_instance

def PSCAnchor.normalW : {p q m l s nw nv : Nat} → {d : Chapter02.PSCData p q m l s nw nv} → @Chapter02.PSCAnchor p q m
  l s nw nv d → @ContinuousLinearMap Real Real Real.semiring Real.semiring m5RealId (Chapter02.RealVector p)
  m5VectorTopology(p) m5VectorAddMonoid(p) Real c5RealTopology Real.instAddCommMonoid m5VectorModule(p) m5RealModule :=
  ( fun {p q m l s nw nv} {d} e => @Finset.sum (Fin nw) m5ScalarRow(p) (@ContinuousLinearMap.addCommMonoid Real Real
  Real.semiring Real.semiring m5RealId (Chapter02.RealVector p) m5VectorTopology(p) m5VectorAddMonoid(p) Real
  c5RealTopology Real.instAddCommMonoid m5VectorModule(p) m5RealModule Chapter02.PSCData.fiberRows._proof_1)
  (@Finset.univ (Fin nw) (Fin.fintype nw)) fun i => @HSMul.hSMul Real m5ScalarRow(p) m5ScalarRow(p) (@instHSMul Real
  m5ScalarRow(p) (@ContinuousLinearMap.instSMul Real Real Real.semiring Real.semiring m5RealId (Chapter02.RealVector p)
  m5VectorTopology(p) m5VectorAddMonoid(p) Real c5RealTopology Real.instAddCommMonoid m5VectorModule(p) m5RealModule
  Real (@NonUnitalNonAssocSemiring.toDistribSMul Real (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring Real
  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing Real (@NonUnitalCommRing.toNonUnitalNonAssocCommRing Real
  (@CommRing.toNonUnitalCommRing Real Real.commRing))))) Chapter02.PSCAnchor.normalW._proof_1
  Chapter02.PSCAnchor.normalW._proof_2)) (@Chapter02.PSCAnchor.nuW p q m l s nw nv d e i) (@Chapter02.PSCData.Wrow p q m
  l s nw nv d i) )
def PSCAnchor.normalV : {p q m l s nw nv : Nat} → {d : Chapter02.PSCData p q m l s nw nv} → @Chapter02.PSCAnchor p q m
  l s nw nv d → @ContinuousLinearMap Real Real Real.semiring Real.semiring m5RealId (Chapter02.RealVector q)
  m5VectorTopology(q) m5VectorAddMonoid(q) Real c5RealTopology Real.instAddCommMonoid m5VectorModule(q) m5RealModule :=
  ( fun {p q m l s nw nv} {d} e => @Finset.sum (Fin nv) m5ScalarRow(q) (@ContinuousLinearMap.addCommMonoid Real Real
  Real.semiring Real.semiring m5RealId (Chapter02.RealVector q) m5VectorTopology(q) m5VectorAddMonoid(q) Real
  c5RealTopology Real.instAddCommMonoid m5VectorModule(q) m5RealModule Chapter02.PSCData.fiberRows._proof_1)
  (@Finset.univ (Fin nv) (Fin.fintype nv)) fun i => @HSMul.hSMul Real m5ScalarRow(q) m5ScalarRow(q) (@instHSMul Real
  m5ScalarRow(q) (@ContinuousLinearMap.instSMul Real Real Real.semiring Real.semiring m5RealId (Chapter02.RealVector q)
  m5VectorTopology(q) m5VectorAddMonoid(q) Real c5RealTopology Real.instAddCommMonoid m5VectorModule(q) m5RealModule
  Real (@NonUnitalNonAssocSemiring.toDistribSMul Real (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring Real
  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing Real (@NonUnitalCommRing.toNonUnitalNonAssocCommRing Real
  (@CommRing.toNonUnitalCommRing Real Real.commRing))))) Chapter02.PSCAnchor.normalW._proof_1
  Chapter02.PSCAnchor.normalW._proof_2)) (@Chapter02.PSCAnchor.nuV p q m l s nw nv d e i) (@Chapter02.PSCData.Vrow p q m
  l s nw nv d i) )
structure PSCKKT (d : PSCData p q m l s nw nv) (e : PSCAnchor d) : Prop where
  w_mem : e.w ∈ d.W
  v_mem : e.v ∈ d.V
  y_mem : e.y ∈ d.Y
  nonlinear_feasible : ∀ j, d.nonlinear j e.w e.v e.y ≤ 0
  coupling_feasible : ∀ i, d.coupling i e.w e.v e.y ≤ 0
  derivative_r : HasFDerivAt d.r e.Dr e.v
  derivative_t : ∀ j, HasFDerivAt (d.t j) (e.Dt j) e.v
  lambda_nonneg : ∀ j, 0 ≤ e.lambda j
  mu_nonneg : ∀ i, 0 ≤ e.mu i
  nuW_nonneg : ∀ i, 0 ≤ e.nuW i
  nuV_nonneg : ∀ i, 0 ≤ e.nuV i
  nonlinear_complementarity : ∀ j, e.lambda j * d.nonlinear j e.w e.v e.y = 0
  coupling_complementarity : ∀ i, e.mu i * d.coupling i e.w e.v e.y = 0
  w_complementarity : ∀ i, e.nuW i * (d.Wrow i e.w-d.Wbound i) = 0
  v_complementarity : ∀ i, e.nuV i * (d.Vrow i e.v-d.Vbound i) = 0
  stationarity_w : ∀ dw, d.a dw + (∑ j, e.lambda j * d.D j dw) +
    (∑ i, e.mu i * d.F i dw) + e.normalW dw = 0
  stationarity_v : ∀ dv, e.Dr dv + (∑ j, e.lambda j * e.Dt j dv) +
    (∑ i, e.mu i * d.G i dv) + e.normalV dv = 0

structure PSCEntry (d : PSCData p q m l s nw nv) where
  data : PSCAnchor d
  kkt : PSCKKT d data
end Chapter02
namespace Chapter02
open scoped BigOperators
variable {p q m l s nw nv : ℕ}
def pscRow (d : PSCData p q m l s nw nv) (e : PSCAnchor d)
    (w : RealVector p) (v : RealVector q) (y : RealVector m) : ℝ :=
  d.r e.v + ∑ j, e.lambda j * d.nonlinear j w e.v y -
    ∑ i, e.mu i * d.G i (v-e.v)
end Chapter02
namespace Chapter05.Quadratic
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def tangent (f : E → ℝ) (a x : E) : ℝ := f a + fderiv ℝ f a (x-a)

/- Completed exact source scalar support; auxiliary only. -/
theorem curvature._proof_1 : @SMulCommClass.{0, 0, 0} Real Real Real (@Algebra.toSMul.{0, 0} Real Real
  Real.instCommSemiring (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring) (@Algebra.id.{0} Real
  Real.instCommSemiring)) (@instSMulOfMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real
  (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) := by
  infer_instance

/- Completed standard closed source proof; necessary compiler support only. -/
theorem curvature._proof_2 : @ContinuousConstSMul Real Real (@UniformSpace.toTopologicalSpace Real
  (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace)) (@instSMulOfMul Real Real.instMul) := by
  infer_instance

/- Completed standard closed source proof; necessary compiler support only. -/
theorem curvature._proof_3 : @ContinuousAdd Real (@UniformSpace.toTopologicalSpace Real
  (@PseudoMetricSpace.toUniformSpace Real Real.pseudoMetricSpace)) (@AddSemigroup.toAdd Real (@AddMonoid.toAddSemigroup
  Real (@SubNegMonoid.toAddMonoid Real (@AddGroup.toSubNegMonoid Real (@AddCommGroup.toAddGroup Real
  Real.instAddCommGroup))))) := by
  infer_instance
attribute [local instance 2000] curvature._proof_2 curvature._proof_3
def curvature :{E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [@NormedSpace Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup E inst)] →
      (E → Real) → E → E → Real :=
  (
    fun {E} [inst : NormedAddCommGroup E] [inst_1 : @NormedSpace Real E Real.normedField c5DomainSeminorm(E,
    inst)] f a x => @DFunLike.coe.{u_1 + 1, u_1 + 1, 1} c5AnalyticForm(E, inst, inst_1) E (fun x => Real)
    (@ContinuousLinearMap.funLike Real Real c5AnalyticRealSemiring c5AnalyticRealSemiring c5AnalyticRealId E
    c5DomainTopology(E, inst) c5DomainAddMonoid(E, inst) Real c5RealTopology c5RealGroupAddMonoid
    c5DomainModule(E, inst, inst_1) c5AnalyticRealModule) (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} (@ContinuousLinearMap Real Real
    c5AnalyticRealSemiring c5AnalyticRealSemiring c5AnalyticRealId E c5DomainTopology(E, inst)
    c5DomainAddMonoid(E, inst) c5AnalyticForm(E, inst, inst_1) (@ContinuousLinearMap.topologicalSpace Real Real
    Real.normedField Real.normedField c5AnalyticRealId E Real c5DomainGroup(E, inst) c5DomainModule(E, inst,
    inst_1) Real.instAddCommGroup c5AnalyticRealModule c5DomainTopology(E, inst) c5RealTopology
    instIsTopologicalAddGroupReal) (@AddCommGroup.toAddCommMonoid c5AnalyticForm(E, inst, inst_1)
    (@ContinuousLinearMap.addCommGroup Real Real.instRing Real Real.instRing E c5DomainTopology(E, inst)
    c5DomainGroup(E, inst) Real c5RealTopology Real.instAddCommGroup c5DomainModule(E, inst, inst_1)
    c5AnalyticRealModule c5AnalyticRealId instIsTopologicalAddGroupReal)) c5DomainModule(E, inst, inst_1)
    (@ContinuousLinearMap.module Real Real Real c5AnalyticRealSemiring c5AnalyticRealSemiring
    c5AnalyticRealSemiring E c5DomainTopology(E, inst) c5DomainAddMonoid(E, inst) c5DomainModule(E, inst,
    inst_1) Real c5RealTopology c5RealGroupAddMonoid c5AnalyticRealModule c5AnalyticRealModule
    Chapter05.Quadratic.curvature._proof_1 Chapter05.Quadratic.curvature._proof_2 c5AnalyticRealId
    Chapter05.Quadratic.curvature._proof_3)) E (fun x => @ContinuousLinearMap Real Real c5AnalyticRealSemiring
    c5AnalyticRealSemiring c5AnalyticRealId E c5DomainTopology(E, inst) c5DomainAddMonoid(E, inst) Real
    c5RealTopology c5RealGroupAddMonoid c5DomainModule(E, inst, inst_1) c5AnalyticRealModule)
    (@ContinuousLinearMap.funLike Real Real c5AnalyticRealSemiring c5AnalyticRealSemiring c5AnalyticRealId E
    c5DomainTopology(E, inst) c5DomainAddMonoid(E, inst) c5AnalyticForm(E, inst, inst_1)
    (@ContinuousLinearMap.topologicalSpace Real Real Real.normedField Real.normedField c5AnalyticRealId E Real
    c5DomainGroup(E, inst) c5DomainModule(E, inst, inst_1) Real.instAddCommGroup c5AnalyticRealModule
    c5DomainTopology(E, inst) c5RealTopology instIsTopologicalAddGroupReal) (@AddCommGroup.toAddCommMonoid
    c5AnalyticForm(E, inst, inst_1) (@ContinuousLinearMap.addCommGroup Real Real.instRing Real Real.instRing E
    c5DomainTopology(E, inst) c5DomainGroup(E, inst) Real c5RealTopology Real.instAddCommGroup c5DomainModule(E,
    inst, inst_1) c5AnalyticRealModule c5AnalyticRealId instIsTopologicalAddGroupReal)) c5DomainModule(E, inst,
    inst_1) (@ContinuousLinearMap.module Real Real Real c5AnalyticRealSemiring c5AnalyticRealSemiring
    c5AnalyticRealSemiring E c5DomainTopology(E, inst) c5DomainAddMonoid(E, inst) c5DomainModule(E, inst,
    inst_1) Real c5RealTopology c5RealGroupAddMonoid c5AnalyticRealModule c5AnalyticRealModule
    Chapter05.Quadratic.curvature._proof_1 Chapter05.Quadratic.curvature._proof_2 c5AnalyticRealId
    Chapter05.Quadratic.curvature._proof_3)) (@fderiv Real (@DenselyNormedField.toNontriviallyNormedField Real
    Real.denselyNormedField) E c5DomainGroup(E, inst) c5DomainModule(E, inst, inst_1) c5DomainTopology(E, inst)
    c5AnalyticForm(E, inst, inst_1) (@ContinuousLinearMap.addCommGroup Real Real.instRing Real Real.instRing E
    c5DomainTopology(E, inst) c5DomainGroup(E, inst) Real c5RealTopology Real.instAddCommGroup c5DomainModule(E,
    inst, inst_1) c5AnalyticRealModule c5AnalyticRealId instIsTopologicalAddGroupReal)
    (@ContinuousLinearMap.module Real Real Real c5AnalyticRealSemiring c5AnalyticRealSemiring
    c5AnalyticRealSemiring E c5DomainTopology(E, inst) c5DomainAddMonoid(E, inst) c5DomainModule(E, inst,
    inst_1) Real c5RealTopology c5RealGroupAddMonoid c5AnalyticRealModule c5AnalyticRealModule
    Chapter05.Quadratic.curvature._proof_1 Chapter05.Quadratic.curvature._proof_2 c5AnalyticRealId
    Chapter05.Quadratic.curvature._proof_3) (@ContinuousLinearMap.topologicalSpace Real Real Real.normedField
    Real.normedField c5AnalyticRealId E Real c5DomainGroup(E, inst) c5DomainModule(E, inst, inst_1)
    Real.instAddCommGroup c5AnalyticRealModule c5DomainTopology(E, inst) c5RealTopology
    instIsTopologicalAddGroupReal) (@fderiv Real (@DenselyNormedField.toNontriviallyNormedField Real
    Real.denselyNormedField) E c5DomainGroup(E, inst) c5DomainModule(E, inst, inst_1) c5DomainTopology(E, inst)
    Real Real.instAddCommGroup c5AnalyticRealModule c5RealTopology f) a) (@HSub.hSub E E E (@instHSub E
    (@SubNegMonoid.toSub E (@AddGroup.toSubNegMonoid E (@AddCommGroup.toAddGroup E c5DomainGroup(E, inst))))) x
    a)) (@HSub.hSub E E E (@instHSub E (@SubNegMonoid.toSub E (@AddGroup.toSubNegMonoid E
    (@AddCommGroup.toAddGroup E c5DomainGroup(E, inst))))) x a)
  )

def cut (f : E → ℝ) (a : E) (α : ℝ) (x : E) : ℝ :=
  tangent f a x + (α/2)*curvature f a x
end Chapter05.Quadratic
namespace Chapter05.Quadratic
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def positiveCurvatureDomain (f : E → ℝ) (a : E) (B : Set E) : Set E :=
  {x ∈ B | 0 < curvature f a x}

def ratioSet (f : E → ℝ) (a : E) (B : Set E) : Set ℝ :=
  (fun x => (f x - tangent f a x) / curvature f a x) ''
    positiveCurvatureDomain f a B

/- Completed source-generated numeral witness; compiler support only. -/
theorem safeScale._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

def safeScale (f : E → ℝ) (a : E) (B : Set E) : ℝ := by
  classical
  exact if (positiveCurvatureDomain f a B).Nonempty then
    min 1 ((@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast safeScale._proof_1)) * sInf (ratioSet f a B)) else 1
end Chapter05.Quadratic
namespace Chapter05.PSQC
open Set
open scoped BigOperators
open Chapter02
variable {p q m l s nw nv : ℕ}
def lagrangian (d : PSCData p q m l s nw nv) (e : PSCAnchor d)
    (v : RealVector q) : ℝ :=
  d.objective e.w v e.y +
    (∑ j, e.lambda j * d.nonlinear j e.w v e.y) +
    ∑ i, e.mu i * d.coupling i e.w v e.y

/- Completed source numeral witness; not a selected proof-body exemption. -/
theorem psqcRow._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

def psqcRow (d : PSCData p q m l s nw nv) (e : PSCAnchor d)
    (α : ℝ) (w : RealVector p) (v : RealVector q) (y : RealVector m) : ℝ :=
  pscRow d e w v y + (α/(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast psqcRow._proof_1))) * Quadratic.curvature (lagrangian d e) e.v v

def fullCut (d : PSCData p q m l s nw nv) (e : PSCAnchor d)
    (α : ℝ) (w : RealVector p) (v : RealVector q) (y : RealVector m) : ℝ :=
  d.a w + d.c y + psqcRow d e α w v y
end Chapter05.PSQC
namespace Chapter02
variable {E I : Type*}
def pscEnvelopeRows (row : I → E → ℝ) (H : List I) (z : E) (beta : ℝ) : Prop :=
  ∀ i ∈ H, row i z ≤ beta

def pscEnvelopeEpigraph (C : Set E) (row : I → E → ℝ) (H : List I) : Set (E × ℝ) :=
  {p | p.1 ∈ C ∧ pscEnvelopeRows row H p.1 p.2}
end Chapter02
namespace Chapter02
open scoped BigOperators
open Set
variable {p q m l s nw nv : ℕ}
/-- Necessary exact source proof obligation; support only. -/
theorem psc_entry_exists_of_minimum (d : PSCData p q m l s nw nv)
    (w : RealVector p) (v : RealVector q) (y : RealVector m)
    (Dr : RealVector q →L[ℝ] ℝ) (Dt : Fin l → RealVector q →L[ℝ] ℝ)
    (hy : y ∈ d.Y) (hrc : ConvexOn ℝ d.V d.r)
    (htc : ∀ j, ConvexOn ℝ d.V (d.t j))
    (hr : HasFDerivAt d.r Dr v) (ht : ∀ j, HasFDerivAt (d.t j) (Dt j) v)
    (hmin : IsMinimizer (d.fiberFeasible y) (d.fiberObjective y) (weightedInsert w v))
    (hslater : ∃ z ∈ d.affineFiber y, ∀ j, d.fiberNonlinear y j z < 0) :
    ∃ e : PSCEntry d, e.data.w = w ∧ e.data.v = v ∧ e.data.y = y ∧
      e.data.Dr = Dr ∧ e.data.Dt = Dt := by
  sorry
end Chapter02
namespace Chapter02
variable {p q m l s nw nv : ℕ}
structure PSCSourceAnchor (d : PSCData p q m l s nw nv) where
  w : RealVector p
  v : RealVector q
  y : RealVector m
  Dr : RealVector q →L[ℝ] ℝ
  Dt : Fin l → RealVector q →L[ℝ] ℝ
  y_mem : y ∈ d.Y
  derivative_r : HasFDerivAt d.r Dr v
  derivative_t : ∀ j, HasFDerivAt (d.t j) (Dt j) v
  minimum : IsMinimizer (d.fiberFeasible y) (d.fiberObjective y) (weightedInsert w v)
  slater : ∃ z ∈ d.affineFiber y, ∀ j, d.fiberNonlinear y j z < 0

def pscSelectSourceEntry (d : PSCData p q m l s nw nv)
    (hr : ConvexOn ℝ d.V d.r) (ht : ∀ j, ConvexOn ℝ d.V (d.t j))
    (a : PSCSourceAnchor d) : PSCEntry d :=
  Classical.choose (psc_entry_exists_of_minimum d a.w a.v a.y a.Dr a.Dt
    a.y_mem hr ht a.derivative_r a.derivative_t a.minimum a.slater)
end Chapter02
namespace Chapter05.PSQC
open Set Chapter02
variable {p q m l s nw nv : ℕ}
/-- Necessary exact source proof obligation; support only. -/
theorem r_onV (d : PSCData p q m l s nw nv) (hr : ConvexOn ℝ univ d.r) :
    ConvexOn ℝ d.V d.r := by
  sorry

/-- Necessary exact source proof obligation; support only. -/
theorem t_onV (d : PSCData p q m l s nw nv)
    (ht : ∀ j, ConvexOn ℝ univ (d.t j)) (j : Fin l) :
    ConvexOn ℝ d.V (d.t j) := by
  sorry

def sourceEntry (d : PSCData p q m l s nw nv)
    (hr : ConvexOn ℝ univ d.r) (ht : ∀ j, ConvexOn ℝ univ (d.t j))
    (a : PSCSourceAnchor d) : PSCEntry d :=
  pscSelectSourceEntry d (r_onV d hr) (t_onV d ht) a
end Chapter05.PSQC
namespace Chapter05.Quadratic
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J : Type*}
structure MasterData (E I J : Type*) where
  f : E → ℝ
  g : J → E → ℝ
  anchor : I → E
  objectiveScale : I → ℝ
  constraintScale : I → J → ℝ
  base : Set E
end Chapter05.Quadratic
namespace Chapter03.OAKKT
open scoped BigOperators
open Chapter02
variable {n m l r k : ℕ}
def intCast (y : IntVector m) : RealVector m := fun i => (y i : ℝ)
end Chapter03.OAKKT
namespace Chapter05.QOA
open Set
open scoped BigOperators
open Chapter02 Chapter03.OAKKT
variable {n p m r : ℕ}
attribute [local instance] Classical.propDecidable
structure Data (n p m r : ℕ) where
  f : Point n p → ℝ
  g : Fin m → Point n p → ℝ
  X : Set (RealVector n)
  Y : Finset (IntVector p)
  A : Fin r → RealVector n
  E : Fin r → RealVector p
  b : Fin r → ℝ
  relaxedY : Set (RealVector p)

def Data.affineFiber (d : Data n p m r) (y : RealVector p) : Set (RealVector n) :=
  {x ∈ d.X | ∀ i, LinearForm (d.A i) (d.E i) (x,y) ≤ d.b i}

def Data.hardFiber (d : Data n p m r) (y : IntVector p) : Set (RealVector n) :=
  d.affineFiber (intCast y)

def Data.fiberObjective (d : Data n p m r) (y : IntVector p) (x : RealVector n) : ℝ :=
  d.f (x,intCast y)

def Data.soft (d : Data n p m r) (y : IntVector p) (j : Fin m) (x : RealVector n) : ℝ :=
  d.g j (x,intCast y)

def Data.feasibleFiber (d : Data n p m r) (y : IntVector p) : Set (RealVector n) :=
  {x ∈ d.hardFiber y | ∀ j, d.soft y j x ≤ 0}

def Data.base (d : Data n p m r) : Set (Point n p) :=
  {z | ∃ y ∈ d.Y, z.2 = intCast y ∧ z.1 ∈ d.hardFiber y}

def Data.original (d : Data n p m r) : Set (Point n p) :=
  {z ∈ d.base | ∀ j, d.g j z ≤ 0}

def Data.relaxation (d : Data n p m r) : Set (Point n p) :=
  {z | z.1 ∈ d.X ∧ z.2 ∈ d.relaxedY ∧
    (∀ i, LinearForm (d.A i) (d.E i) z ≤ d.b i) ∧ ∀ j, d.g j z ≤ 0}

def Data.activeY (d : Data n p m r) : Finset (IntVector p) := by
  classical
  exact d.Y.filter (fun y => (d.hardFiber y).Nonempty)

structure Token (n p m : ℕ) where
  anchor : Point n p
  objectiveScale : ℝ
  constraintScale : Fin m → ℝ

def Token.Safe (d : Data n p m r) (t : Token n p m) : Prop :=
  (0 ≤ t.objectiveScale ∧
    t.objectiveScale ≤ Quadratic.safeScale d.f t.anchor d.base) ∧
  ∀ j, 0 ≤ t.constraintScale j ∧
    t.constraintScale j ≤ Quadratic.safeScale (d.g j) t.anchor d.base

def masterData (d : Data n p m r) :
    Quadratic.MasterData (Point n p) (Token n p m) (Fin m) :=
  ⟨d.f,d.g,Token.anchor,Token.objectiveScale,Token.constraintScale,d.base⟩

def Data.restSet (d : Data n p m r) (y : IntVector p) : Set (RealVector (n+m)) :=
  {q ∈ weightedX ⁻¹' d.hardFiber y |
    ∀ i, weightedLiftRows (Fin.elim0 : Fin 0 → RealVector n → ℝ) (d.soft y) i q ≤ 0}

def Data.restCost (_d : Data n p m r) : RealVector (n+m) →L[ℝ] ℝ :=
  weightedLiftObjective (fun _ : Fin m => 1)

structure Event (d : Data n p m r) where
  target : IntVector p
  target_mem : target ∈ d.Y
  x : RealVector n
  restoration : Option (RealVector m)
  objectiveScale : ℝ
  constraintScale : Fin m → ℝ

def Event.anchor {d : Data n p m r} (e : Event d) : Point n p :=
  (e.x,intCast e.target)

def Event.token {d : Data n p m r} (e : Event d) : Token n p m :=
  ⟨e.anchor,e.objectiveScale,e.constraintScale⟩

def EventValid (d : Data n p m r) (e : Event d) : Prop :=
  e.token.Safe d ∧ match e.restoration with
  | none => IsMinimizer (d.feasibleFiber e.target) (d.fiberObjective e.target) e.x
  | some s => ¬ (d.feasibleFiber e.target).Nonempty ∧
      IsMinimizer (d.restSet e.target) d.restCost (weightedInsert e.x s)
end Chapter05.QOA
namespace Chapter05.QOA
open Set
open scoped BigOperators
open Chapter02 Chapter05.Quadratic
variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def constraintBase (d : MasterData E I J) (H : List I) : Set E :=
  {x | x ∈ d.base ∧ ∀ i ∈ H, ∀ j, cut (d.g j) (d.anchor i)
    (d.constraintScale i j) x ≤ 0}
end Chapter05.QOA
namespace Chapter05.PSQC.Mixed
open Set Chapter02 Chapter03.OAKKT
open scoped BigOperators
variable {p q m l s nw nv : ℕ}
attribute [local instance] Classical.propDecidable
structure Context (p q m l s nw nv : ℕ) where
  data : PSCData p q m l s nw nv
  integers : Finset (IntVector m)
  relaxedY : Set (RealVector m)
  Y_eq : data.Y = {y | ∃ k ∈ integers, y = intCast k}
  W_nonempty : data.W.Nonempty
  V_nonempty : data.V.Nonempty
  W_compact : IsCompact data.W
  V_compact : IsCompact data.V
  r_convex : ConvexOn ℝ univ data.r
  t_convex : ∀ j, ConvexOn ℝ univ (data.t j)
  r_C2 : ContDiff ℝ 2 data.r
  t_C2 : ∀ j, ContDiff ℝ 2 (data.t j)
  fiber_slater : ∀ k ∈ integers, (data.fiberFeasible (intCast k)).Nonempty →
    ∃ x ∈ data.affineFiber (intCast k), ∀ j, data.fiberNonlinear (intCast k) j x < 0
  relaxed_compact : IsCompact relaxedY
  relaxed_convex : Convex ℝ relaxedY
  relaxed_contains : ∀ k ∈ integers, intCast k ∈ relaxedY

/- Completed exact source compiler proof; auxiliary only. -/
theorem pointW._proof_1 : @RingHomCompTriple.{0, 0, 0} Real Real Real Real.semiring Real.semiring Real.semiring
  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) (@RingHom.id.{0} Real
  (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real
  Real.semiring)) := by
  infer_instance

def pointW : {p q m : Nat} → @ContinuousLinearMap Real Real Real.semiring Real.semiring m5RealId (Chapter02.Point
  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q) m) (@instTopologicalSpaceProd (Chapter02.RealVector
  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) (Chapter02.RealVector m) m5VectorTopology((@HAdd.hAdd Nat Nat
  Nat (@instHAdd Nat instAddNat) p q)) m5VectorTopology(m)) (@Prod.instAddCommMonoid (Chapter02.RealVector (@HAdd.hAdd
  Nat Nat Nat (@instHAdd Nat instAddNat) p q)) (Chapter02.RealVector m) m5VectorAddMonoid((@HAdd.hAdd Nat Nat Nat
  (@instHAdd Nat instAddNat) p q)) m5VectorAddMonoid(m)) (Chapter02.RealVector p) m5VectorTopology(p)
  m5VectorAddMonoid(p) (@Prod.instModule Real (Chapter02.RealVector (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p
  q)) (Chapter02.RealVector m) Real.semiring m5VectorAddMonoid((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q))
  m5VectorAddMonoid(m) m5VectorModule((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5VectorModule(m))
  m5VectorModule(p) :=
  ( fun {p q m} => @ContinuousLinearMap.comp Real Real Real Real.semiring Real.semiring Real.semiring m5RealId m5RealId
  m5RealId (Chapter02.Point (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q) m) (@instTopologicalSpaceProd
  (Chapter02.RealVector (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) (Chapter02.RealVector m)
  m5VectorTopology((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5VectorTopology(m))
  (@Prod.instAddCommMonoid (Chapter02.RealVector (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q))
  (Chapter02.RealVector m) m5VectorAddMonoid((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q))
  m5VectorAddMonoid(m)) (Chapter02.RealVector (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q))
  m5VectorTopology((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5VectorAddMonoid((@HAdd.hAdd Nat Nat Nat
  (@instHAdd Nat instAddNat) p q)) (Chapter02.RealVector p) m5VectorTopology(p) m5VectorAddMonoid(p) (@Prod.instModule
  Real (Chapter02.RealVector (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) (Chapter02.RealVector m)
  Real.semiring m5VectorAddMonoid((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5VectorAddMonoid(m)
  m5VectorModule((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5VectorModule(m)) m5VectorModule((@HAdd.hAdd
  Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5VectorModule(p) Chapter05.PSQC.Mixed.pointW._proof_1
  (@Chapter02.weightedX p q) (@ContinuousLinearMap.fst Real Real.semiring (Chapter02.RealVector (@HAdd.hAdd Nat Nat Nat
  (@instHAdd Nat instAddNat) p q)) m5VectorTopology((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q))
  m5VectorAddMonoid((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5VectorModule((@HAdd.hAdd Nat Nat Nat
  (@instHAdd Nat instAddNat) p q)) (Chapter02.RealVector m) m5VectorTopology(m) m5VectorAddMonoid(m) m5VectorModule(m))
  )
/- Completed exact source compiler proof; auxiliary only. -/
theorem couplingLinear._proof_1 : @ContinuousAdd.{0} Real (@UniformSpace.toTopologicalSpace.{0} Real
  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) (@Distrib.toAdd.{0} Real
  (@NonUnitalNonAssocSemiring.toDistrib.{0} Real (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
  (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))))) := by
  infer_instance

def couplingLinear : {p q m l s nw nv : Nat} → Chapter05.PSQC.Mixed.Context p q m l s nw nv → Fin s →
  @ContinuousLinearMap Real Real Real.semiring Real.semiring m5RealId (Chapter02.RealVector (@HAdd.hAdd Nat Nat Nat
  (@instHAdd Nat instAddNat) p q)) m5VectorTopology((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q))
  m5VectorAddMonoid((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) Real c5RealTopology Real.instAddCommMonoid
  m5VectorModule((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5RealModule :=
  ( fun {p q m l s nw nv} c i => @HAdd.hAdd m5ScalarRow((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q))
  m5ScalarRow((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5ScalarRow((@HAdd.hAdd Nat Nat Nat (@instHAdd
  Nat instAddNat) p q)) (@instHAdd m5ScalarRow((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q))
  (@ContinuousLinearMap.add Real Real Real.semiring Real.semiring m5RealId (Chapter02.RealVector (@HAdd.hAdd Nat Nat Nat
  (@instHAdd Nat instAddNat) p q)) m5VectorTopology((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q))
  m5VectorAddMonoid((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) Real c5RealTopology Real.instAddCommMonoid
  m5VectorModule((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5RealModule
  Chapter05.PSQC.Mixed.couplingLinear._proof_1)) (@ContinuousLinearMap.comp Real Real Real Real.semiring Real.semiring
  Real.semiring m5RealId m5RealId m5RealId (Chapter02.RealVector (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p
  q)) m5VectorTopology((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) m5VectorAddMonoid((@HAdd.hAdd Nat Nat
  Nat (@instHAdd Nat instAddNat) p q)) (Chapter02.RealVector p) m5VectorTopology(p) m5VectorAddMonoid(p) Real
  c5RealTopology Real.instAddCommMonoid m5VectorModule((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q))
  m5VectorModule(p) m5RealModule Chapter05.PSQC.Mixed.pointW._proof_1 (@Chapter02.PSCData.F p q m l s nw nv
  (@Chapter05.PSQC.Mixed.Context.data p q m l s nw nv c) i) (@Chapter02.weightedX p q)) (@ContinuousLinearMap.comp Real
  Real Real Real.semiring Real.semiring Real.semiring m5RealId m5RealId m5RealId (Chapter02.RealVector (@HAdd.hAdd Nat
  Nat Nat (@instHAdd Nat instAddNat) p q)) m5VectorTopology((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q))
  m5VectorAddMonoid((@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) (Chapter02.RealVector q)
  m5VectorTopology(q) m5VectorAddMonoid(q) Real c5RealTopology Real.instAddCommMonoid m5VectorModule((@HAdd.hAdd Nat Nat
  Nat (@instHAdd Nat instAddNat) p q)) m5VectorModule(q) m5RealModule Chapter05.PSQC.Mixed.pointW._proof_1
  (@Chapter02.PSCData.G p q m l s nw nv (@Chapter05.PSQC.Mixed.Context.data p q m l s nw nv c) i) (@Chapter02.weightedV
  p q)) )
def Context.qd (c : Context p q m l s nw nv) : QOA.Data (p+q) m l s where
  f z := c.data.objective (weightedX z.1) (weightedV z.1) z.2
  g j z := c.data.nonlinear j (weightedX z.1) (weightedV z.1) z.2
  X := {x | weightedX x ∈ c.data.W ∧ weightedV x ∈ c.data.V}
  Y := c.integers
  A i k := couplingLinear c i (Pi.single k 1)
  E i k := c.data.E i (Pi.single k 1)
  b := c.data.b
  relaxedY := c.relaxedY

structure FeasibleEvent (c : Context p q m l s nw nv) where
  target : IntVector m
  target_mem : target ∈ c.integers
  source : PSCSourceAnchor c.data
  source_y : source.y = intCast target
  scale : ℝ

def FeasibleEvent.entry {c : Context p q m l s nw nv} (e : FeasibleEvent c) :
    PSCEntry c.data := sourceEntry c.data c.r_convex c.t_convex e.source

def FeasibleEvent.Valid {c : Context p q m l s nw nv} (e : FeasibleEvent c) : Prop :=
  0 ≤ e.scale ∧ e.scale ≤ Quadratic.safeScale (lagrangian c.data e.entry.data)
    e.entry.data.v c.data.V

def FeasibleEvent.toQOA {c : Context p q m l s nw nv} (e : FeasibleEvent c) : QOA.Event c.qd :=
  ⟨e.target,e.target_mem,weightedInsert e.source.w e.source.v,none,0,fun _ => 0⟩

structure RestorationEvent (c : Context p q m l s nw nv) where
  event : QOA.Event c.qd
  slack : RealVector l
  restoration_eq : event.restoration = some slack

inductive Event (c : Context p q m l s nw nv) where
  | feasible : FeasibleEvent c → Event c
  | restoration : RestorationEvent c → Event c

def Event.toQOA {c : Context p q m l s nw nv} : Event c → QOA.Event c.qd
  | .feasible e => e.toQOA
  | .restoration e => e.event

def Event.target {c : Context p q m l s nw nv} (e : Event c) : IntVector m := e.toQOA.target

def Event.anchor {c : Context p q m l s nw nv} (e : Event c) : Point (p+q) m := e.toQOA.anchor

def EventValid (c : Context p q m l s nw nv) : Event c → Prop
  | .feasible e => e.Valid
  | .restoration e => QOA.EventValid c.qd e.event

def Event.constraintTokens {c : Context p q m l s nw nv} : Event c → List (QOA.Token (p+q) m l)
  | .feasible _ => []
  | .restoration e => [e.event.token]

def Event.objectiveRows {c : Context p q m l s nw nv} : Event c → List (Point (p+q) m → ℝ)
  | .feasible e => [fun z => fullCut c.data e.entry.data e.scale (weightedX z.1) (weightedV z.1) z.2]
  | .restoration _ => []

def constraintTokens {c : Context p q m l s nw nv} (seed : QOA.Token (p+q) m l)
    (H : List (Event c)) : List (QOA.Token (p+q) m l) :=
  seed :: H.flatMap Event.constraintTokens

def objectiveRows (c : Context p q m l s nw nv) (seed : QOA.Token (p+q) m l)
    (H : List (Event c)) : List (Point (p+q) m → ℝ) :=
  Quadratic.cut c.qd.f seed.anchor seed.objectiveScale :: H.flatMap Event.objectiveRows

def master (c : Context p q m l s nw nv) (seed : QOA.Token (p+q) m l)
    (H : List (Event c)) : Set (Point (p+q) m × ℝ) :=
  pscEnvelopeEpigraph (QOA.constraintBase (QOA.masterData c.qd) (constraintTokens seed H))
    (fun row => row) (objectiveRows c seed H)
end Chapter05.PSQC.Mixed
namespace Chapter03.OAKKT
open scoped BigOperators
open Chapter02
variable {n m l r k : ℕ}
def integral (p : Point n m) : Prop := ∃ y : IntVector m, p.2 = intCast y
end Chapter03.OAKKT
namespace Chapter03.OAExec
open scoped BigOperators
open Chapter02 Chapter03.OAKKT
variable {n m l r : ℕ}
def keepBest (f : Point n m → ℝ) (old : Option (Point n m)) (p : Point n m) :
    Option (Point n m) :=
  match old with
  | none => some p
  | some u => if f p < f u then some p else some u
end Chapter03.OAExec
namespace Chapter05.QOA.Exec
open Chapter02 Chapter03.OAKKT
variable {n p m r : ℕ}
attribute [local instance] Classical.propDecidable
structure State (d : Data n p m r) where
  history : List (Event d)
  incumbent : Option (Point n p)
  lower : ℝ
  primaries : List (IntVector p)

def SeedValid (d : Data n p m r) (seed : Token n p m) : Prop :=
  IsMinimizer d.relaxation d.f seed.anchor ∧ seed.Safe d

def loopOpen (d : Data n p m r) (epsilon : ℝ) (s : State d) : Prop :=
  ∀ u, s.incumbent = some u → epsilon < d.f u - s.lower

def nextIncumbent {d : Data n p m r} (s : State d) (e : Event d) : Option (Point n p) :=
  if e.restoration = none then Chapter03.OAExec.keepBest d.f s.incumbent e.anchor
  else s.incumbent
end Chapter05.QOA.Exec
namespace Chapter05.QOA.Exec
open Set Chapter02 Chapter03.OAKKT
variable {n p m r : ℕ} {d : Data n p m r}
attribute [local instance] Classical.propDecidable
inductive Stop (d : Data n p m r) where
  | exhausted
  | infeasible
  | stored (point : Point n p)

def StoredCorrect (epsilon : ℝ) (s : State d) (u : Point n p) : Prop :=
  s.incumbent = some u ∧ u ∈ d.original ∧
    (∃ e ∈ s.history, e.restoration = none ∧ e.anchor = u) ∧
    ∀ z ∈ d.original, d.f u ≤ d.f z + epsilon

inductive Initialization (d : Data n p m r) where
  | empty (certificate : ¬ d.relaxation.Nonempty)
  | integral (seed : Token n p m) (valid : SeedValid d seed)
      (integer : ∃ y ∈ d.Y, seed.anchor.2 = intCast y)
  | fractional (seed : Token n p m) (valid : SeedValid d seed)
      (noninteger : ¬ ∃ y ∈ d.Y, seed.anchor.2 = intCast y)
end Chapter05.QOA.Exec
namespace Chapter05.PSQC.Mixed.Exec
open Set Chapter02 Chapter03.OAKKT
variable {p q m l s nw nv : ℕ}
attribute [local instance] Classical.propDecidable
structure State (c : Context p q m l s nw nv) where
  history : List (Event c)
  incumbent : Option (Point (p+q) m)
  lower : ℝ
  primaries : List (IntVector m)

def State.project {c : Context p q m l s nw nv} (a : State c) : QOA.Exec.State c.qd :=
  ⟨a.history.map Event.toQOA, a.incumbent, a.lower, a.primaries⟩

def initialState (c : Context p q m l s nw nv) (seed : QOA.Token (p+q) m l) : State c :=
  ⟨[], none, c.qd.f seed.anchor, []⟩

def loopOpen (c : Context p q m l s nw nv) (epsilon : ℝ) (a : State c) : Prop :=
  QOA.Exec.loopOpen c.qd epsilon a.project

structure Batch (c : Context p q m l s nw nv) (seed : QOA.Token (p+q) m l)
    (a : State c) where
  point : Point (p+q) m × ℝ
  minimum : IsMinimizer (Mixed.master c seed a.history) Prod.snd point
  pool : List ((Point (p+q) m × ℝ) × Event c)
  includes : point ∈ pool.map Prod.fst
  valid : ∀ v ∈ pool, v.1 ∈ Mixed.master c seed a.history ∧
    EventValid c v.2 ∧ v.1.1.2 = intCast v.2.target
end Chapter05.PSQC.Mixed.Exec
namespace Chapter05.PSQC.Mixed.Exec
open Set Chapter02 Chapter03.OAKKT
variable {p q m l s nw nv : ℕ}
attribute [local instance] Classical.propDecidable
variable {c : Context p q m l s nw nv}
def Batch.events {seed : QOA.Token (p+q) m l} {a : State c}
    (b : Batch c seed a) : List (Event c) := b.pool.map Prod.snd

/-- Necessary exact source proof obligation; support only. -/
theorem Batch.primaryEvent_exists {seed : QOA.Token (p+q) m l} {a : State c}
    (b : Batch c seed a) : ∃ e ∈ b.events, b.point.1.2 = intCast e.target := by
  sorry

def Batch.primaryEvent {seed : QOA.Token (p+q) m l} {a : State c}
    (b : Batch c seed a) : Event c := Classical.choose b.primaryEvent_exists

def pushEvent (a : State c) (e : Event c) : State c :=
  ⟨a.history ++ [e], QOA.Exec.nextIncumbent a.project e.toQOA, a.lower, a.primaries⟩

def pushEvents : State c → List (Event c) → State c
  | a, [] => a
  | a, e :: H => pushEvents (pushEvent a e) H

def advance {seed : QOA.Token (p+q) m l} (a : State c) (b : Batch c seed a) : State c :=
  let t := pushEvents {a with lower := b.point.2} b.events
  {t with primaries := a.primaries ++ [b.primaryEvent.target]}

inductive RawStep (c : Context p q m l s nw nv) (seed : QOA.Token (p+q) m l)
    (epsilon : ℝ) : State c → State c → Prop
  | step {a : State c} (open_gap : loopOpen c epsilon a) (b : Batch c seed a) :
      RawStep c seed epsilon a (advance a b)

inductive Reachable (c : Context p q m l s nw nv) (seed : QOA.Token (p+q) m l)
    (epsilon : ℝ) : State c → Prop
  | initial : Reachable c seed epsilon (initialState c seed)
  | next {a b : State c} (before : Reachable c seed epsilon a)
      (step : RawStep c seed epsilon a b) : Reachable c seed epsilon b
inductive Decision (c : Context p q m l s nw nv) (seed : QOA.Token (p+q) m l)
    (a : State c) where
  | empty (certificate : ¬ (Mixed.master c seed a.history).Nonempty)
  | batch (reply : Batch c seed a)

abbrev Selector (c : Context p q m l s nw nv) (seed : QOA.Token (p+q) m l) :=
  (a : State c) → Decision c seed a

/-- Necessary exact source proof obligation; support only. -/
theorem closed_gap_incumbent {epsilon : ℝ} {a : State c}
    (hc : ¬ loopOpen c epsilon a) :
    ∃ u, a.incumbent = some u ∧ c.qd.f u - a.lower ≤ epsilon := by
  sorry

structure RunResult (c : Context p q m l s nw nv) where
  state : State c
  stop : QOA.Exec.Stop c.qd
  decisions : ℕ

def closedResult (epsilon : ℝ) (a : State c) (hc : ¬ loopOpen c epsilon a) : RunResult c :=
  ⟨a, QOA.Exec.Stop.stored (Classical.choose (closed_gap_incumbent hc)), 0⟩

def run {seed : QOA.Token (p+q) m l} (select : Selector c seed) (epsilon : ℝ) :
    ℕ → State c → RunResult c
  | 0, a => if hc : loopOpen c epsilon a then ⟨a, QOA.Exec.Stop.exhausted, 0⟩
      else closedResult epsilon a hc
  | fuel+1, a => if hc : loopOpen c epsilon a then
      match select a with
      | Decision.empty _ => ⟨a, QOA.Exec.Stop.infeasible, 1⟩
      | Decision.batch b =>
        let result := run select epsilon fuel (advance a b)
        {result with decisions := result.decisions + 1}
      else closedResult epsilon a hc

def StoredCorrect (epsilon : ℝ) (a : State c) (u : Point (p+q) m) : Prop :=
  QOA.Exec.StoredCorrect epsilon a.project u ∧
    ∃ e ∈ a.history, e.toQOA.restoration = none ∧ e.anchor = u

def StopCorrect (epsilon : ℝ) (a : State c) : QOA.Exec.Stop c.qd → Prop
  | QOA.Exec.Stop.exhausted => False
  | QOA.Exec.Stop.infeasible => ¬ c.qd.original.Nonempty
  | QOA.Exec.Stop.stored u => StoredCorrect epsilon a u

inductive Answer (c : Context p q m l s nw nv) where
  | infeasible
  | initial (point : Point (p+q) m)
  | loop (seed : QOA.Token (p+q) m l) (result : RunResult c)

def solve (epsilon : ℝ) (init : QOA.Exec.Initialization c.qd)
    (select : (seed : QOA.Token (p+q) m l) → Selector c seed) : Answer c :=
  match init with
  | QOA.Exec.Initialization.empty _ => Answer.infeasible
  | QOA.Exec.Initialization.integral seed _ _ => Answer.initial seed.anchor
  | QOA.Exec.Initialization.fractional seed _ _ =>
    Answer.loop seed (run (select seed) epsilon (c.qd.activeY.card+1) (initialState c seed))

def AnswerCorrect (epsilon : ℝ) : Answer c → Prop
  | Answer.infeasible => ¬ c.qd.original.Nonempty
  | Answer.initial z => IsMinimizer c.qd.original c.qd.f z
  | Answer.loop seed result => Reachable c seed epsilon result.state ∧
      StopCorrect epsilon result.state result.stop ∧ result.decisions ≤ c.qd.activeY.card+1
/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_source_initialized_return {epsilon : ℝ} (heps : 0 ≤ epsilon)
    (init : QOA.Exec.Initialization c.qd)
    (select : (seed : QOA.Token (p+q) m l) → Selector c seed) :
    AnswerCorrect epsilon (solve epsilon init select) := by
  sorry
/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_source_selector_finite_return {seed : QOA.Token (p+q) m l} (hs : QOA.Exec.SeedValid c.qd seed) {epsilon : ℝ} (heps : 0 ≤ epsilon)
    (select : Selector c seed) :
    let result := run select epsilon (c.qd.activeY.card + 1) (initialState c seed)
    Reachable c seed epsilon result.state ∧
    StopCorrect epsilon result.state result.stop ∧ result.decisions ≤ c.qd.activeY.card + 1 := by
  sorry
/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_source_selector_integer_bound {seed : QOA.Token (p+q) m l}
    (hs : QOA.Exec.SeedValid c.qd seed) {epsilon : ℝ} (heps : 0 ≤ epsilon)
    (select : Selector c seed) :
    (run select epsilon (c.qd.activeY.card+1) (initialState c seed)).decisions ≤
      c.integers.card + 1 := by
  sorry
/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_initialization_exists (c : Context p q m l s nw nv) :
    Nonempty (QOA.Exec.Initialization c.qd) := by
  sorry
/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_reachable_total_chain_bound {seed : QOA.Token (p+q) m l} (hs : QOA.Exec.SeedValid c.qd seed)
    {epsilon : ℝ} (heps : 0 ≤ epsilon) {s : State c}
    (h : Reachable c seed epsilon s) : s.primaries.length ≤ c.qd.activeY.card + 1 := by
  sorry
/-- Complete accepted source interface; one component of the scoped family. -/
theorem palomar_stored_zero_exact {a : State c} {u : Point (p+q) m} (h : StoredCorrect 0 a u) :
    IsMinimizer c.qd.original c.qd.f u := by
  sorry
end Chapter05.PSQC.Mixed.Exec

