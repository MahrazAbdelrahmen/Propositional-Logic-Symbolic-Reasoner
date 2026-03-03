# Propositional Logic Symbolic Reasoner

A symbolic reasoning system for classical propositional logic, written in Prolog. The system permits evaluation of logical formulae, determination of tautologies and contradictions, checking of logical equivalence and entailment, application of inference rules, forward-chaining proof search, and conversion to normal forms.

## Requirements

SWI-Prolog 8.0 or later.

## Usage

    swipl -g "reasoner:run_demo" -t halt reasoner.pl

To query interactively:

    swipl reasoner.pl

## Syntax

Formulae are expressed using the following functors.

| Functor      | Meaning          |
|--------------|------------------|
| `neg(P)`     | Negation         |
| `and(P, Q)`  | Conjunction      |
| `or(P, Q)`   | Disjunction      |
| `imp(P, Q)`  | Implication      |
| `iff(P, Q)`  | Biconditional    |

Propositional atoms are any Prolog atoms, e.g. `p`, `q`, `rain`.

## Predicates

**`tautology(F)`** — succeeds if F is true under every possible assignment.

**`satisfiable(F)`** — succeeds if F is true under at least one assignment.

**`unsatisfiable(F)`** — succeeds if F is false under every assignment.

**`logically_equivalent(F, G)`** — succeeds if F and G share identical truth conditions.

**`entails(Assumptions, Conclusion)`** — succeeds if the conjunction of Assumptions logically entails Conclusion.

**`infer(Rule, Premises, Conclusion)`** — applies a named inference rule to a list of premises.

**`prove(KB, Goal)`** — attempts to derive Goal from a knowledge base KB by forward chaining, up to a depth of six steps.

**`to_nnf(F, NNF)`** — converts F to Negation Normal Form.

**`to_cnf(F, CNF)`** — converts F to Conjunctive Normal Form.

**`print_truth_table(F)`** — prints the full truth table for F.

## Example Queries

    ?- tautology(or(p, neg(p))).
    ?- logically_equivalent(imp(p,q), or(neg(p),q)).
    ?- entails([p, imp(p,q)], q).
    ?- infer(modus_ponens, [rain, imp(rain,wet)], C).
    ?- prove([p, imp(p,q), imp(q,r)], r).
    ?- print_truth_table(imp(p,q)).